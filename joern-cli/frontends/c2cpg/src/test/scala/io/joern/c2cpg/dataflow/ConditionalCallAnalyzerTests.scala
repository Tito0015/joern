package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.DataFlowCodeToCpgSuite
import io.joern.dataflowengineoss.language.*
import io.joern.dataflowengineoss.queryengine.condition.CallRule
import io.shiftleft.codepropertygraph.generated.nodes.Call
import io.shiftleft.semanticcpg.language.*

class ConditionalCallAnalyzerTests extends DataFlowCodeToCpgSuite {

  "OpenBSD M_WAITOK during suspend" should {
    val cpg = code("""
        |#define M_WAITOK 1
        |#define DVACT_SUSPEND 2
        |void panic();
        |void* malloc(int size, int type, int flags);
        |
        |void test_activate(int action) {
        |    if (action == DVACT_SUSPEND) {
        |        malloc(1024, 0, M_WAITOK); // target bad call
        |    } else {
        |        panic();                   // hard stop
        |        malloc(128, 0, M_WAITOK);  // unreachable
        |    }
        |}
        |""".stripMargin)

    val method       = cpg.method("test_activate").head
    val action       = method.parameter.name("action").head
    val mallocWaitOk = CallRule("malloc", argument = Some((3, BigInt(1))), expanded = true)
    val panic        = CallRule("panic")
    val targetCalls  = Vector(mallocWaitOk)
    val hardStops    = Vector(panic)

    "find the sleeping malloc when action is DVACT_SUSPEND" in {
      val results =
        method.conditionallyReachesCalls(Map(action -> BigInt(2)), targetCalls, hardStops).l
      results.size shouldBe 1
      val result = results.head
      result.root shouldBe method
      result.target.name shouldBe "malloc"
      result.target.code shouldBe "malloc(1024, 0, M_WAITOK)"
    }

    "find no sleeping malloc when action is not DVACT_SUSPEND (pruned at panic)" in {
      val results =
        method.conditionallyReachesCalls(Map(action -> BigInt(0)), targetCalls, hardStops).l
      results shouldBe empty
    }
  }

  "switch on seeded action" should {
    val cpg = code("""
        |#define DVACT_RESUME 4
        |#define M_WAITOK 1
        |void panic();
        |void sink(void);
        |void* malloc(int size, int type, int flags);
        |
        |void test_switch(int act) {
        |  switch (act) {
        |  case DVACT_RESUME:
        |    sink();
        |    break;
        |  default:
        |    panic();
        |    break;
        |  }
        |}
        |""".stripMargin)

    val method = cpg.method("test_switch").head
    val act    = method.parameter.name("act").head
    val panic  = CallRule("panic")

    "reach sink when act matches resume case" in {
      val results = method
        .conditionallyReachesCalls(Map(act -> BigInt(4)), Vector(CallRule("sink")), Vector(panic))
        .l
      results.size shouldBe 1
      results.head.target.name shouldBe "sink"
    }

    "not reach sink when act misses resume case and panic prunes default" in {
      val results = method
        .conditionallyReachesCalls(Map(act -> BigInt(0)), Vector(CallRule("sink")), Vector(panic))
        .l
      results shouldBe empty
    }
  }

  "interprocedural dwxe-style activate" should {
    val cpg = code("""
        |#define M_WAITOK 1
        |#define M_TEMP 127
        |#define DVACT_RESUME 4
        |void panic();
        |void* malloc(int size, int type, int flags);
        |
        |void dwxe_init(int sc) {
        |  int len = 16;
        |  malloc(len, M_TEMP, M_WAITOK);
        |}
        |
        |void dwxe_activate(int act) {
        |  switch (act) {
        |  case DVACT_RESUME:
        |    dwxe_init(0);
        |    break;
        |  default:
        |    panic();
        |    break;
        |  }
        |}
        |
        |void recurse_helper(int n) {
        |  if (n > 0) {
        |    recurse_helper(n);
        |  }
        |}
        |""".stripMargin)

    val activate     = cpg.method("dwxe_activate").head
    val act          = activate.parameter.name("act").head
    val mallocWaitOk = CallRule("malloc", argument = Some((3, BigInt(1))), expanded = true)
    val panic        = CallRule("panic")

    "find malloc in callee with call chain on path when act is DVACT_RESUME" in {
      val results =
        activate.conditionallyReachesCalls(Map(act -> BigInt(4)), Vector(mallocWaitOk), Vector(panic)).l
      results.size shouldBe 1
      val result = results.head
      result.root shouldBe activate
      result.target.name shouldBe "malloc"
      val callNames = result.path.collect { case call: Call => call.name }
      callNames.filter(name => name == "dwxe_init" || name == "malloc") shouldBe List("dwxe_init", "malloc")
    }

    "find no malloc when act does not enter resume case" in {
      val results =
        activate.conditionallyReachesCalls(Map(act -> BigInt(0)), Vector(mallocWaitOk), Vector(panic)).l
      results shouldBe empty
    }

    "terminate on direct self-recursion without re-entering the same callee" in {
      val helper  = cpg.method("recurse_helper").head
      val nParam  = helper.parameter.name("n").head
      val results =
        helper.conditionallyReachesCalls(Map(nParam -> BigInt(1)), Vector(CallRule("recurse_helper")), Vector.empty).l
      results.size shouldBe 1
      results.head.target.name shouldBe "recurse_helper"
    }
  }

  "multi-file OpenBSD sili_pci_activate wrapper chain" should {
    val cpg = code(
      """
        |#include "sili.h"
        |int config_activate_children(struct device *, int);
        |
        |int sili_pci_activate(struct device *self, int act) {
        |  struct sili_softc *sc = (struct sili_softc *)self;
        |  int rv = 0;
        |
        |  switch (act) {
        |  case DVACT_RESUME:
        |    sili_resume(sc);
        |    rv = config_activate_children(self, act);
        |    break;
        |  default:
        |    rv = config_activate_children(self, act);
        |    break;
        |  }
        |  return (rv);
        |}
        |""".stripMargin,
      "sili_pci.c"
    ).moreCode(
      """
        |#include "sili.h"
        |
        |int sili_ccb_alloc(struct sili_port *sp) {
        |  sp->sp_ccbs = mallocarray(32, sizeof(int), M_DEVBUF, M_WAITOK);
        |  return 0;
        |}
        |
        |int sili_ata_probe(void *xsc, int port, int lun) {
        |  struct sili_softc *sc = xsc;
        |  struct sili_port *sp = &sc->sc_ports[port];
        |  if (lun != 0) {
        |    return 0;
        |  }
        |  if (sili_ccb_alloc(sp) != 0)
        |    return 0;
        |  return 1;
        |}
        |
        |void sili_resume(struct sili_softc *sc) {
        |  int i;
        |  for (i = 0; i < sc->sc_nports; i++) {
        |    sili_ata_probe(sc, i, 0);
        |  }
        |}
        |""".stripMargin,
      "sili.c"
    ).moreCode(
      """
        |#include "sili.h"
        |
        |void *mallocarray(unsigned long nmemb, unsigned long size, int type, int flags) {
        |  if (flags & M_NOWAIT) {
        |    return malloc(size * nmemb, type, flags & ~M_WAITOK);
        |  }
        |  return malloc(size * nmemb, type, flags | M_ZERO);
        |}
        |""".stripMargin,
      "kern_malloc.c"
    ).moreCode(
      """
        |#define M_WAITOK 0x0001
        |#define M_NOWAIT 0x0002
        |#define M_ZERO   0x0008
        |#define M_DEVBUF 2
        |#define DVACT_SUSPEND 2
        |#define DVACT_RESUME  3
        |
        |struct device { int dv_unit; };
        |struct sili_port { void *sp_ccbs; };
        |struct sili_softc {
        |  int sc_nports;
        |  struct sili_port sc_ports[4];
        |};
        |
        |void panic(const char *);
        |void *malloc(unsigned long size, int type, int flags);
        |void *mallocarray(unsigned long nmemb, unsigned long size, int type, int flags);
        |void sili_resume(struct sili_softc *sc);
        |int sili_ata_probe(void *xsc, int port, int lun);
        |int sili_ccb_alloc(struct sili_port *sp);
        |""".stripMargin,
      "sili.h"
    )

    val activate = cpg.method.nameExact("sili_pci_activate").filterNot(_.isExternal).head
    val act      = activate.parameter.index(2).head
    val targets  =
      Vector(CallRule("malloc", argument = Some(3 -> BigInt(0x0001)), mask = Some(BigInt(0x0001)), expanded = true))
    val hardStops = Vector(CallRule("panic"))

    "reach malloc across translation units and mallocarray wrapper on DVACT_RESUME" in {
      val results =
        activate.conditionallyReachesCalls(Map(act -> BigInt(3)), targets, hardStops).l
      results.size shouldBe 1
      val result = results.head
      result.root shouldBe activate
      result.target.name shouldBe "malloc"
      result.target.code shouldBe "malloc(size * nmemb, type, flags | M_ZERO)"
      val chain = result.path.collect {
        case call: Call
            if Set("sili_resume", "sili_ata_probe", "sili_ccb_alloc", "mallocarray", "malloc").contains(call.name) =>
          call.name
      }
      chain shouldBe List("sili_resume", "sili_ata_probe", "sili_ccb_alloc", "mallocarray", "malloc")
    }

    "prune the resume chain when act is DVACT_SUSPEND" in {
      val results =
        activate.conditionallyReachesCalls(Map(act -> BigInt(2)), targets, hardStops).l
      results shouldBe empty
    }

    "prune sleeping malloc when mallocarray is called with M_NOWAIT" in {
      val allocMethod = cpg.method.nameExact("mallocarray").filterNot(_.isExternal).head
      val flagsParam  = allocMethod.parameter.nameExact("flags").head
      val results     =
        allocMethod.conditionallyReachesCalls(Map(flagsParam -> BigInt(0x0002)), targets, hardStops).l
      results shouldBe empty
    }
  }

  "helper dead-end and enum/local constant propagation" should {
    val cpg = code("""
        |#define M_WAITOK 1
        |enum dvact { DVACT_SUSPEND = 2, DVACT_RESUME = 3 };
        |void panic(void);
        |void* malloc(int size, int type, int flags);
        |
        |void fatal_wrapper(int cond) {
        |  if (cond == DVACT_SUSPEND) {
        |    panic();
        |  }
        |}
        |
        |void driver_activate(int act) {
        |  int local_act = act;
        |  fatal_wrapper(local_act);
        |  malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

    val method       = cpg.method.nameExact("driver_activate").head
    val actParam     = method.parameter.nameExact("act").head
    val mallocWaitOk = CallRule("malloc", argument = Some((3, BigInt(1))), expanded = true)
    val panicRule    = CallRule("panic")

    "stop caller continuation when callee hits hardStop on every path" in {
      val results =
        method.conditionallyReachesCalls(Map(actParam -> BigInt(2)), Vector(mallocWaitOk), Vector(panicRule)).l
      results shouldBe empty
    }

    "continue caller after callee when callee returns normally" in {
      val results =
        method.conditionallyReachesCalls(Map(actParam -> BigInt(3)), Vector(mallocWaitOk), Vector(panicRule)).l
      results.size shouldBe 1
      results.head.target.code shouldBe "malloc(64, 0, M_WAITOK)"
    }
  }

}

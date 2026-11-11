package io.joern.dataflowengineoss.queryengine.condition

import io.shiftleft.codepropertygraph.generated.{ControlStructureTypes, DispatchTypes, Operators}
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.semanticcpg.language.*

import scala.collection.mutable

/** One path from a method entry to a call that matched a target [[CallRule]] under the supplied initial conditions.
  *
  * @param root
  *   the method whose CFG was walked
  * @param target
  *   the matching call (the "bad call")
  * @param path
  *   CFG nodes from the method's first successor through `target`, in visit order
  */
final case class ConditionalCallResult(root: Method, target: Call, path: List[CfgNode])

private final case class SwitchPruneInfo(cases: List[(JumpTarget, Option[Expression])], hasDefault: Boolean)

private final case class WalkOutcome(
  results: Vector[ConditionalCallResult],
  canReturnNormally: Boolean,
  truncated: Boolean
)

/** CFG walker that finds calls matching `targetCalls` which remain reachable after seeding parameters, pruning `if` /
  * `switch` branches when the discriminant is known, and descending into static callees.
  *
  * @param root
  *   entry method (reported on every [[ConditionalCallResult]])
  * @param initialConditions
  *   known integer values of incoming parameters for the entry method
  * @param targetCalls
  *   rules identifying the "bad calls" to report
  * @param hardStops
  *   rules identifying known dead ends (`panic`, `exit`, …)
  * @param maxCallDepth
  *   how many nested callee bodies to explore (entry method counts as one level)
  */
class ConditionalCallAnalyzer(
  root: Method,
  initialConditions: Map[MethodParameterIn, BigInt],
  targetCalls: Vector[CallRule],
  hardStops: Vector[CallRule],
  maxCallDepth: Int = 12
) {

  private val outcomeCache = mutable.HashMap.empty[(Long, Vector[(String, BigInt)]), WalkOutcome]

  def analyze(): Vector[ConditionalCallResult] =
    walkMethod(
      method = root,
      conditions = initialConditions,
      callStack = Set(root.id),
      depthRemaining = maxCallDepth
    ).results

  private def walkMethod(
    method: Method,
    conditions: Map[MethodParameterIn, BigInt],
    callStack: Set[Long],
    depthRemaining: Int
  ): WalkOutcome = {
    val initialState = conditions.map { case (param, value) => param.name -> value }
    val cacheKey     = (method.id, initialState.toVector.sortBy(_._1))
    outcomeCache.get(cacheKey) match {
      case Some(cached) => return cached
      case None         =>
    }

    val state        = resolveLocalConstants(method, initialState)
    val branchBodies = branchBodiesFor(method)
    val switchByCond = switchPruneFor(method)
    val results      = mutable.ArrayBuffer.empty[ConditionalCallResult]
    val visited      = mutable.HashSet.empty[Long]
    val queue        = mutable.Queue.empty[(CfgNode, List[CfgNode])]
    var reachesExit  = false
    var wasTruncated = false

    def enqueue(node: CfgNode, path: List[CfgNode]): Unit = {
      if (visited.add(node.id)) queue.enqueue((node, path))
    }

    def successors(node: CfgNode): Iterator[CfgNode] = {
      val next = node.cfgNext
      node match {
        case expr: Expression if branchBodies.contains(expr.id) =>
          evalGuard(expr, state) match {
            case Some(true) =>
              val falseIds = branchBodies(expr.id)._2
              next.filterNot(successor => falseIds.contains(successor.id))
            case Some(false) =>
              val trueIds = branchBodies(expr.id)._1
              next.filterNot(successor => trueIds.contains(successor.id))
            case None =>
              next
          }
        case condNode if switchByCond.contains(condNode.id) =>
          filterSwitchSuccessors(condNode, next, switchByCond(condNode.id), state)
        case _ => next
      }
    }

    def descendIntoCallee(call: Call, localPath: List[CfgNode]): Boolean = {
      if (!isDescendableCall(call)) return true
      implicit val resolver: ICallResolver = NoResolve
      val callees                          = call.callee.isNotStub.filterNot(_.isExternal).toVector.distinctBy(_.id)
      if (callees.isEmpty) true
      else if (depthRemaining <= 1) {
        wasTruncated = true
        true
      } else {
        var anyCanReturn = false
        callees.foreach { callee =>
          if (callStack.contains(callee.id)) {
            wasTruncated = true
            anyCanReturn = true
          } else {
            val seed   = seedCalleeConditions(callee, call, state)
            val nested = walkMethod(
              method = callee,
              conditions = seed,
              callStack = callStack + callee.id,
              depthRemaining = depthRemaining - 1
            )
            nested.results.foreach { res =>
              results += res.copy(path = localPath ++ res.path)
            }
            if (nested.canReturnNormally) anyCanReturn = true
            if (nested.truncated) wasTruncated = true
          }
        }
        anyCanReturn
      }
    }

    method.cfgNext.foreach(entry => enqueue(entry, List(entry)))

    while (queue.nonEmpty) {
      val (node, path) = queue.dequeue()
      node match {
        case _: MethodReturn =>
          reachesExit = true
        case call: Call if hardStops.exists(_.matches(call, state)) =>
        case call: Call                                             =>
          if (targetCalls.exists(_.matches(call, state))) {
            results += ConditionalCallResult(root, call, path)
          }
          val calleeReturns = descendIntoCallee(call, path)
          if (calleeReturns) {
            val nextNodes = successors(call).toVector
            if (nextNodes.isEmpty) reachesExit = true
            nextNodes.foreach(succ => enqueue(succ, path :+ succ))
          }
        case other =>
          val nextNodes = successors(other).toVector
          if (nextNodes.isEmpty) reachesExit = true
          nextNodes.foreach(succ => enqueue(succ, path :+ succ))
      }
    }

    val outcome = WalkOutcome(results.toVector, reachesExit, wasTruncated)
    if (!wasTruncated) outcomeCache.put(cacheKey, outcome)
    outcome
  }

  private def resolveLocalConstants(method: Method, initialState: Map[String, BigInt]): Map[String, BigInt] = {
    val assignsByLhs = method.call
      .nameExact(Operators.assignment)
      .l
      .flatMap { assign =>
        assign.argumentOption(1).collect { case id: Identifier => id.name -> assign.argumentOption(2) }
      }
      .groupMap(_._1)(_._2)
    var curState = initialState
    var changed  = true
    while (changed) {
      changed = false
      assignsByLhs.toVector.sortBy(_._1).foreach { case (name, rhsOpts) =>
        if (!curState.contains(name) && rhsOpts.size == 1) {
          rhsOpts.head.flatMap(rhs => evalExpr(rhs, curState)).foreach { value =>
            curState = curState.updated(name, value)
            changed = true
          }
        }
      }
    }
    curState
  }

  private def isDescendableCall(call: Call): Boolean =
    call.dispatchType != DispatchTypes.INLINED && !call.name.startsWith("<")

  private def seedCalleeConditions(
    callee: Method,
    callSite: Call,
    callerState: Map[String, BigInt]
  ): Map[MethodParameterIn, BigInt] =
    callee.parameter.l.flatMap { param =>
      callSite.argumentOption(param.index).flatMap(expr => evalExpr(expr, callerState)).map(param -> _)
    }.toMap

  private def branchBodiesFor(method: Method): Map[Long, (Set[Long], Set[Long])] =
    method.controlStructure
      .filter(_.controlStructureType == ControlStructureTypes.IF)
      .flatMap { cs =>
        val trueIds  = Iterator.single(cs).whenTrue.ast.collectAll[CfgNode].id.toSet
        val falseIds = Iterator.single(cs).whenFalse.ast.collectAll[CfgNode].id.toSet
        Iterator.single(cs).condition.map(cond => cond.id -> (trueIds, falseIds))
      }
      .toMap

  private def switchPruneFor(method: Method): Map[Long, SwitchPruneInfo] =
    method.controlStructure
      .filter(_.controlStructureType == ControlStructureTypes.SWITCH)
      .flatMap { cs =>
        val caseEntries = mutable.ListBuffer.empty[(JumpTarget, Option[Expression])]
        var hasDefault  = false
        cs.whenTrue.headOption.foreach { body =>
          val children = body.astChildren.l.sortBy(_.order)
          var idx      = 0
          while (idx < children.length) {
            children(idx) match {
              case jt: JumpTarget =>
                if (jt.name == "default") {
                  hasDefault = true
                  caseEntries += (jt -> None)
                  idx += 1
                } else {
                  val labelExpr = children.lift(idx + 1).collect {
                    case expr: Expression if !expr.isInstanceOf[JumpTarget] => expr
                  }
                  caseEntries += (jt -> labelExpr)
                  idx += (if (labelExpr.isDefined) 2 else 1)
                }
              case _ =>
                idx += 1
            }
          }
        }
        val info = SwitchPruneInfo(caseEntries.toList, hasDefault)
        Iterator.single(cs).condition.map(cond => cond.id -> info)
      }
      .toMap

  private def filterSwitchSuccessors(
    condNode: CfgNode,
    next: Iterator[CfgNode],
    info: SwitchPruneInfo,
    state: Map[String, BigInt]
  ): Iterator[CfgNode] =
    condNode match {
      case expr: Expression =>
        evalExpr(expr, state) match {
          case None        => next
          case Some(value) =>
            var anyUnknown = false
            val matchedIds = mutable.Set.empty[Long]
            info.cases.foreach { case (jt, labelExpr) =>
              labelExpr match {
                case None        =>
                case Some(label) =>
                  evalExpr(label, state) match {
                    case None                            => anyUnknown = true
                    case Some(labelV) if labelV == value => matchedIds += jt.id
                    case Some(_)                         =>
                  }
              }
            }
            if (anyUnknown) next
            else if (matchedIds.nonEmpty) {
              next.filter {
                case jt: JumpTarget => matchedIds.contains(jt.id)
                case _              => false
              }
            } else if (info.hasDefault) {
              next.filter {
                case jt: JumpTarget => jt.name == "default"
                case _              => false
              }
            } else {
              next.filterNot(_.isInstanceOf[JumpTarget])
            }
        }
      case _ => next
    }

  private def evalGuard(expr: Expression, state: Map[String, BigInt]): Option[Boolean] =
    evalExpr(expr, state).map(_ != 0)

  private def evalExpr(expr: Expression, state: Map[String, BigInt]): Option[BigInt] =
    CallRule.evalConstantExpr(expr, state)

}

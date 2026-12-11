package lisa.utils

import lisa.utils.fol.FOL.{_, given}
import lisa.utils.unification.UnificationUtils._
import org.scalatest.funsuite.AnyFunSuite

class MatcherSuite extends AnyFunSuite:
  private given RewriteContext = RewriteContext.empty
  private val x, y, a = variable[Ind]
  private val f = Constant[Ind >>: Ind >>: Ind]("matcher-f")

  test("identity matching retains the target variable's subtype and metadata"):
    class AnnotatedVariable(id: Identifier, val annotation: String) extends Variable[Ind](id)
    val target = new AnnotatedVariable(x.id, "target")
    for (reference, expected) <- Seq((x, target), (f(x)(x), f(target)(target))) do
      val matched = matchExpr(reference, expected).get
      assert(matched(x).get eq target)
      assert(matched(x).get.asInstanceOf[AnnotatedVariable].annotation == "target")

  test("repeated variables respect identity constraints in either traversal order"):
    assert(matchExpr(f(x)(x), f(x)(a)).isEmpty)
    assert(matchExpr(f(x)(x), f(a)(x)).isEmpty)
    val matched = matchExpr(f(x)(x), f(a)(a)).get
    assert(matched(x).contains(a))

  test("identity matching preserves existing assignments and rejects conflicts"):
    val initial = Substitution.empty
    val matched = matchExpr(x, x, initial).get
    assert(matched(x).contains(x))
    assert(!initial.contains(x))
    assert(matchExpr(x, a, matched).isEmpty)
    assert(matchExpr(x, x, initial + (x -> a)).isEmpty)
    val replacement = λ(y, y)(x)
    val assigned = initial + (x -> replacement)
    assert(matchExpr(x, x, assigned).get(x).get eq replacement)

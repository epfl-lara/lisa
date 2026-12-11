package lisa.utils.prooflib

import lisa.kernel.proof.{RunningTheory, SCProofChecker}
import lisa.utils.fol.FOL._
import lisa.utils.prooflib.BasicStepTactic._
import org.scalatest.funsuite.AnyFunSuite

class InstantiationSuite extends AnyFunSuite:
  private object TestLibrary extends Library:
    val theory = new RunningTheory

  import TestLibrary.*
  private given TestLibrary.type = TestLibrary
  private given OutputManager = new OutputManager:
    val stringWriter = java.io.Writer.nullWriter()
    def finishOutput(exception: Exception): Nothing = throw exception

  private val p, q = variable[Prop]
  private val P = variable[Ind >>: Prop]
  private val x, a = variable[Ind]
  private val identity = Theorem(p |- p) { have(thesis) by Hypothesis }
  private val universal = Theorem(forall(x, P(x) ==> P(x))) {
    val h = have(P(x) |- P(x)) by Hypothesis
    val implication = have(() |- (P(x) ==> P(x))) by RightImplies.withParameters(P(x), P(x))(h)
    have(thesis) by RightForall.withParameters(P(x) ==> P(x), x)(implication)
  }

  private def check(source: THM, arguments: Seq[SubstPair | Expr[Ind]], expected: Sequent, steps: Int): Unit =
    val proof = new BaseProof(identity.asInstanceOf[THMFromProof])
    val instantiated = proof.InstantiatedFact(source, arguments)
    assert(lisa.utils.K.isSameSequent(instantiated.result.underlying, expected.underlying))
    assert(instantiated.proof.size == steps)
    val (_, index) = proof.sequentAndIntOfFact(instantiated)
    assert(index == 0)
    assert(SCProofChecker.checkSCProof(proof.toSCProof).isValid)
    if steps == 1 then
      assert(proof.toSCProof.steps.size == 1)
      assert(proof.toSCProof.steps.head.isInstanceOf[SC.InstSchema])

  test("emit a schema instantiation once, without a subproof wrapper"):
    check(identity, Seq(p := q), q |- q, 1)

  test("preserve quantifiers in schema-only instantiations"):
    check(universal, Seq(P := λ(x, q)), () |- forall(x, q ==> q), 1)

  test("resolve positional instantiation premises"):
    check(universal, Seq(a), () |- (P(a) ==> P(a)), 3)

  test("resolve positional premises after schema instantiation"):
    check(universal, Seq(P := λ(x, q), a), () |- (q ==> q), 4)

  test("produce no instantiation steps without arguments"):
    val proof = new BaseProof(identity.asInstanceOf[THMFromProof])
    val instantiated = proof.InstantiatedFact(identity, Seq.empty)
    assert(instantiated.result == identity.statement)
    assert(instantiated.proof.isEmpty)

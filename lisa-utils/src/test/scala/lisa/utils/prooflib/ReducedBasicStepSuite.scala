package lisa.utils.prooflib

import lisa.kernel.proof.{RunningTheory, SCProofChecker}
import lisa.utils.LisaException.InvalidKernelJustificationComputation
import lisa.utils.fol.FOL._
import lisa.utils.prooflib.BasicStepTactic._
import org.scalatest.funsuite.AnyFunSuite

class ReducedBasicStepSuite extends AnyFunSuite:
  private object TestLibrary extends Library:
    val theory = new RunningTheory

  import TestLibrary.*
  private given TestLibrary.type = TestLibrary
  private given OutputManager = new OutputManager:
    val stringWriter = java.io.Writer.nullWriter()
    def finishOutput(exception: Exception): Nothing = throw exception

  private val p, q = variable[Prop]
  private val x = variable[Ind]
  private val P = variable[Ind >>: Prop]
  private lazy val owner = Theorem(p |- p) { have(thesis) by Hypothesis }

  test("emit explicit cuts without checking their sequents"):
    for valid <- Seq(true, false) do
      val proof = new BaseProof(owner.asInstanceOf[THMFromProof])
      given proof.type = proof
      val premise = have(p |- p) by Hypothesis
      val goal = if valid then p |- p else () |- q
      val result = have(goal) by Cut.withParameters(p)(premise, premise)
      assert(result.scps.isInstanceOf[SC.Cut])
      assert(result.scps.premises == Seq(premise.position, premise.position))
      assert(SCProofChecker.checkSCProof(proof.toSCProof).isValid == valid)

  test("defer freshness and premise-count failures to the kernel"):
    val proof = new BaseProof(owner.asInstanceOf[THMFromProof])
    given proof.type = proof
    val premise = have(P(x) |- P(x)) by Hypothesis
    have(P(x) |- forall(x, P(x))) by RightForall.withParameters(P(x), x)(premise)
    assert(!SCProofChecker.checkSCProof(proof.toSCProof).isValid)

    val other = new BaseProof(owner.asInstanceOf[THMFromProof])
    val judgement = RightAnd.withParameters(using TestLibrary, other)(p, q)()(p /\ q)
    judgement match
      case step: other.ValidProofTactic => other.newProofStep(step)
      case _ => fail("Expected an unchecked kernel step")
    assert(!SCProofChecker.checkSCProof(other.toSCProof).isValid)

  test("reject an invalid emitted step before registering its theorem"):
    val name = "ReducedBasicStepSuite.invalid"
    intercept[InvalidKernelJustificationComputation]:
      THM(() |- p, name, 1, "ReducedBasicStepSuite.scala", Theorem) {
        have(thesis) by RightRefl.withParameters(p)
      }
    assert(theory.getTheorem(name).isEmpty)

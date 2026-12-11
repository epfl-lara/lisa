package lisa.hol

import lisa.SetTheoryLibrary._
import lisa.hol.VarsAndFunctions._
import lisa.maths.SetTheory.Functions.Predef._
import lisa.maths.SetTheory.Types.TypingHelpers._
import lisa.utils.K
import lisa.utils.fol.{FOL => F}
import lisa.utils.fol.FOL.{_, given}
import lisa.utils.prooflib.BasicStepTactic._
import org.scalatest.funsuite.AnyFunSuite

class CleanSuite extends AnyFunSuite:
  private given lisa.SetTheoryLibrary.type = lisa.SetTheoryLibrary

  private object Owner extends lisa.Main:
    val theorem = Theorem(⊤):
      have(thesis) by Restate
    val atom = Variable[Prop](Identifier("clean-schema"))
    val schema = Theorem(atom |- atom):
      have(thesis) by Hypothesis

  private val p = Variable[Prop](Identifier("clean-p"))
  private val q = Variable[Prop](Identifier("clean-q"))
  private val a = TypeVariable(Identifier("clean-A"))
  private val x = TypedVariable(Identifier("clean-x"), a)
  private val y = Variable[Ind](Identifier("clean-y"))

  private def freshProof(): BaseProof = new BaseProof(Owner.theorem.asInstanceOf[THMFromProof])

  private def check(proof: BaseProof): Unit =
    assert(K.SCProofChecker.checkSCProof(proof.toSCProof) match
      case K.SCProofCheckerJudgement.SCValidProof(_, sorry) => !sorry
      case _ => false)
    assert(proof.justifications.forall(!_.withSorry))

  test("reuse an unchanged local step without emitting any certificate nodes"):
    val proof = freshProof()
    given proof.type = proof
    val premise = have(Hypothesis(p |- p))
    val before = proof.toSCProof.totalLength
    for _ <- 1 to 3 do
      assert(HOLSteps.Clean(premise) eq premise)
      assert(HOLSteps.Clean.allVariables(premise) == premise)
      assert(HOLSteps.Clean.allTypeVars(premise) == premise)
      assert(HOLSteps.Clean.allComposites(premise) == premise)
    assert(proof.toSCProof.totalLength == before)
    check(proof)

  test("keep no-op cleanup independent of ambient assumptions"):
    val proof = freshProof()
    given proof.type = proof
    proof.addAssumption(q)
    val premise = have(Hypothesis(p |- p))
    val cleaned = HOLSteps.Clean(premise)
    assert(cleaned eq premise)
    assert(!cleaned.statement.left.contains(q))
    assert(proof.getAssumptions == List(q))
    check(proof)

  test("remove unused typing and non-emptiness without inheriting ambient assumptions"):
    val proof = freshProof()
    given proof.type = proof
    proof.addAssumption(q)
    val premise = have(Hypothesis((x ∈ a, p) |- p))
    val cleaned = HOLSteps.Clean(premise)
    assert(cleaned.statement == (p |- p))
    assert(proof.getAssumptions == List(q))
    val length = proof.length
    assert(HOLSteps.Clean(cleaned) eq cleaned)
    assert(proof.length == length)
    check(proof)

  test("retain a typing assumption used by the conclusion"):
    val proof = freshProof()
    given proof.type = proof
    val premise = have(Hypothesis(x ∈ a |- x ∈ a))
    assert(HOLSteps.Clean(premise) eq premise)
    assert(!HOLSteps.Clean.variable(x :: a)(premise).isValid)
    check(proof)

  test("discharge non-emptiness witnessed by a retained typed variable"):
    val proof = freshProof()
    given proof.type = proof
    val premise = have(Hypothesis((x ∈ a, F.exists(y, y ∈ a)) |- x ∈ a))
    val cleaned = HOLSteps.Clean(premise)
    assert(cleaned.statement == (x ∈ a |- x ∈ a))
    check(proof)

  test("remove truth and OL-equivalent duplicate assumptions"):
    val proof = freshProof()
    given proof.type = proof
    proof.addAssumption(q)
    val premise = have(Hypothesis((p, p /\ ⊤, ⊤) |- p))
    val cleaned = HOLSteps.Clean(premise)
    assert(cleaned.statement.left.size == 1)
    assert(isSame(cleaned.statement.left.head, p))
    assert(!cleaned.statement.left.contains(q))
    check(proof)

  test("derive codomain non-emptiness without carrying ambient assumptions"):
    val proof = freshProof()
    given proof.type = proof
    val b = TypeVariable(Identifier("clean-B"))
    val f = TypedVariable(Identifier("clean-f"), a ->: b)
    val domainNonEmpty = F.exists(y, y ∈ a)
    val codomainNonEmpty = F.exists(y, y ∈ b)
    proof.addAssumption(q)
    val premise = have(Hypothesis((f ∈ f.typ, domainNonEmpty, codomainNonEmpty) |- f ∈ f.typ))
    val cleaned = HOLSteps.Clean(premise)
    assert(cleaned.statement == ((f ∈ f.typ, domainNonEmpty) |- f ∈ f.typ))
    assert(proof.getAssumptions == List(q))
    check(proof)

  test("materialize only one restatement at an explicit tactic boundary"):
    val proof = freshProof()
    given proof.type = proof
    val premise = have(Hypothesis(p |- p))
    val before = proof.toSCProof.totalLength
    val cleaned = have(HOLSteps.Clean.all(premise))
    assert(cleaned.statement == premise.statement)
    assert(proof.toSCProof.totalLength == before + 1)
    assert(cleaned.scps.isInstanceOf[K.Restate])
    check(proof)

  test("import an unchanged external theorem once"):
    val proof = freshProof()
    given proof.type = proof
    val cleaned = HOLSteps.Clean(Owner.theorem)
    assert(cleaned.statement == Owner.theorem.statement)
    assert(proof.length == 1)
    assert(cleaned.scps.isInstanceOf[K.Restate])
    assert(HOLSteps.Clean(cleaned) eq cleaned)
    assert(proof.length == 1)
    check(proof)

  test("import an unchanged enclosing proof step into a subproof"):
    val proof = freshProof()
    given proof.type = proof
    val premise = have(Hypothesis(p |- p))
    val nested = have(TacticSubproof { ip ?=>
      ip.cleanAssumptions
      val cleaned = HOLSteps.Clean(premise)
      assert(cleaned.host eq ip)
      assert(ip.length == 1)
      assert(cleaned.scps.isInstanceOf[K.Restate])
      assert(HOLSteps.Clean(cleaned) eq cleaned)
    })
    assert(nested.statement == premise.statement)
    check(proof)

  test("resolve an instantiated fact before assigning the cleanup step index"):
    val proof = freshProof()
    given proof.type = proof
    val instance = Owner.schema of (Owner.atom := q)
    val cleaned = HOLSteps.Clean(instance)
    assert(cleaned.statement == (q |- q))
    assert(proof.length == 2 && cleaned.position == 1)
    assert(cleaned.scps.isInstanceOf[K.Restate])
    assert(cleaned.scps.premises == Seq(0))
    check(proof)

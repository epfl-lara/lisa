package lisa.automation.superposition

import lisa.automation.superposition.bench.FofEvaluation
import lisa.automation.{ProofSyntax => K}
import lisa.tptp.KernelParser.problemToKernel
import lisa.tptp.KernelParser.strictMapAtom
import lisa.tptp.KernelParser.strictMapTerm
import lisa.tptp.KernelParser.strictMapVariable
import org.scalatest.funsuite.AnyFunSuite
import sctptp.LVL2.RightSubstIffForall
import sctptp.Parser
import sctptp.{SequentCalculus => SC}

import java.io.File
import java.nio.file.Files

class ProofExportTest extends AnyFunSuite:

  // Needs equality, so the proof carries substitution steps.
  private val problemText =
    """fof(a1, axiom, ![X]: (p(X) => q(X))).
      |fof(a2, axiom, p(a)).
      |fof(a3, axiom, a = b).
      |fof(c, conjecture, q(b)).
      |""".stripMargin

  private def tempDir(): File = Files.createTempDirectory("proof-export").toFile

  private def problemFile(text: String = problemText): File =
    val f = new File(tempDir(), "EXP001+1.p")
    Files.writeString(f.toPath, text)
    f

  private def assertValid(proof: K.ProofCertificate): Unit =
    proof.check match
      case Right(theorem) =>
        assert(!theorem.usesSorry)
      case other => fail(s"invalid proof: $other")

  test("a serialized kernel proof reads back and checks") {
    val parsed = problemToKernel(problemFile())(using (strictMapAtom, strictMapTerm, strictMapVariable))
    val proof = Prover.proveKernel(Prover.fromTptp(parsed)).fold(o => fail(s"not refuted: $o"), identity)
    val dir = tempDir()
    ProofExport.writeKernel(ProofFormat.Serialized, "EXP001+1", proof, dir)
    val (name, back) = ProofExport.readSerialized(dir)
    assert(name == "EXP001+1")
    assert(back.conclusion == proof.conclusion)
    assert(back.imports == proof.imports)
    assert(!back.steps.exists(_.isInstanceOf[K.Subproof]))
    assert(back.steps.exists(_.isInstanceOf[K.RightSubst]))
    assert(!back.steps.exists {
      case _: K.LeftSubstEq | _: K.RightSubstEq => true
      case _ => false
    })
    assertValid(back)
  }

  test("the Lisa TSTP export is not implemented yet") {
    val proof = K.ProofCertificate(IndexedSeq(K.RestateTrue(K.Sequent(Set.empty, Set(K.top)))))
    intercept[NotImplementedError](ProofExport.writeKernel(ProofFormat.LisaTstp, "x", proof, tempDir()))
  }

  test("Harness one writes a serialized proof that check accepts") {
    val out = tempDir()
    FofEvaluation.main(Array("one", problemFile().getPath, out.getPath, "proof=serialized", "timeout=20000"))
    assert(ProofExport.hasSerialized(out))
    assertValid(ProofExport.readSerialized(out)._2)
    val report = new java.io.ByteArrayOutputStream()
    Console.withOut(report)(FofEvaluation.main(Array("check", out.getPath)))
    assert(report.toString.contains("1 of 1 proofs valid"), report.toString)
  }

  test("Harness one writes a checked SC-TPTP refutation with quantified naming") {
    val input = problemFile(
      """fof(witness, axiom, ? [X] : ((p(X) & q(X)) | (q(X) & p(X)))).
        |fof(no_p, axiom, ! [Y] : ~p(Y)).
        |""".stripMargin
    )
    val out = tempDir()
    FofEvaluation.main(Array("one", input.getPath, out.getPath, "proof=sc-tptp", "threshold=2", "timeout=20000"))
    val proof = Parser.reconstructProof(new File(out, "proof.p"))
    assert(SC.checkProof(proof) == SC.StepCheckOK)
    assert(proof.conclusion == SC.Sequent(Nil, Nil))
    assert(proof.steps.exists(_.isInstanceOf[RightSubstIffForall]))
  }

  test("the batch worker writes a checked SC-TPTP proof to the per-problem directory") {
    val input = problemFile()
    val out = tempDir()
    FofEvaluation.main(Array("solve1", input.getPath, s"proofDir=$out", "proof=sc-tptp", "timeout=20000"))
    val proof = Parser.reconstructProof(new File(out, "EXP001+1/proof.p"))
    assert(SC.checkProof(proof) == SC.StepCheckOK)
  }

  test("Harness one writes the CASC derivation to proof.p") {
    val out = tempDir()
    FofEvaluation.main(Array("one", problemFile().getPath, out.getPath, "mode=uncert", "proof=casc-tstp", "timeout=20000"))
    val tstp = new File(out, "proof.p")
    assert(tstp.isFile)
    assert(Files.readString(tstp.toPath).contains("SZS output start CNFRefutation"))
  }

  test("a proof format the pipeline cannot produce is rejected") {
    val out = tempDir().getPath
    intercept[RuntimeException](FofEvaluation.main(Array("one", problemFile().getPath, out, "mode=uncert", "proof=serialized")))
    intercept[RuntimeException](FofEvaluation.main(Array("one", problemFile().getPath, out, "proof=casc-tstp")))
    val error = intercept[RuntimeException](FofEvaluation.main(Array("one", problemFile().getPath, out, "orthologic=on", "proof=sc-tptp")))
    assert(error.getMessage.contains("orthologic=off"))
  }

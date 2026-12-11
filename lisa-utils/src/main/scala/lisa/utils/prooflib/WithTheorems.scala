package lisa.utils.prooflib

import lisa.kernel.proof.RunningTheory
import lisa.utils.KernelHelpers._
import lisa.utils.LisaException
import lisa.utils.UserLisaException
import lisa.utils.UserLisaException._
import lisa.utils.prooflib.ProofTacticLib.ProofTactic
import lisa.utils.prooflib.ProofTacticLib.UnimplementedProof
import lisa.utils.prooflib._

import scala.collection.mutable

trait WithTheorems {
  library: Library =>

  /**
   * Conclude the proof with the declared statement before checking or serializing it.
   */
  private def concludeProof(statement: K.Sequent, proof: K.SCProof): K.SCProof =
    if statement != proof.conclusion && K.isSameSequent(statement, proof.conclusion) then proof.appended(SC.Restate(statement, proof.length - 1))
    else proof

  /**
   * The main builder for proofs. It is a mutable object that can be used to build a proof step by step.
   * It is used either to construct a theorem/lemma ([[BaseProof]]) or to construct a subproof ([[InnerProof]]).
   * We can add proof tactics to it producing intermediate results. In the end, obtain a [[K.SCProof]] from it.
   *
   * @param assump list of starting assumptions, usually propagated from outer proofs.
   */
  sealed abstract class Proof(assump: List[F.Expr[F.Prop]]) {

    val possibleGoal: Option[F.Sequent]
    type SelfType = this.type
    type OutsideFact >: JUSTIFICATION
    type Fact = ProofStep | InstantiatedFact | OutsideFact | Int

    /**
     * A proven fact (from a previously proven step, a theorem or a definition) with specific instantiations of free variables.
     *
     * @param fact The base fact
     * @param insts The instantiation of free variables
     */
    case class InstantiatedFact(
        fact: Fact,
        insts: Seq[F.SubstPair | F.Expr[F.Ind]]
    ) {
      val baseFormula: F.Sequent = sequentOfFact(fact)
      val (result, proof) = {
        val (terms, substPairs) = insts.partitionMap { e =>
          if e.isInstanceOf[F.Expr[?]] then Left(e.asInstanceOf[F.Expr[F.Ind]])
          else Right(e.asInstanceOf[F.SubstPair])
        }

        val (s1, p1) = if substPairs.isEmpty then (baseFormula, Seq()) else baseFormula.instantiateWithProof(substPairs.map(sp => (sp._1, sp._2)).toMap, -1)
        val (s2, p2) = if terms.isEmpty then (s1, Seq.empty) else s1.instantiateForallWithProof(terms, p1.length - 1)
        (s2, p1 ++ p2)
      }

    }

    val library: WithTheorems.this.type = WithTheorems.this

    private val steps = mutable.ArrayBuffer.empty[ProofStep]
    private val imports = mutable.ArrayBuffer.empty[(OutsideFact, F.Sequent)]
    private lazy val justificationIndices = mutable.HashMap.empty[JUSTIFICATION, Int]
    private var instantiatedFacts: List[(InstantiatedFact, Int)] = Nil
    private var assumptions: List[F.Expr[F.Prop]] = assump
    private var eliminations: List[(F.Expr[F.Prop], (Int, F.Sequent) => List[K.SCProofStep])] = Nil

    def cleanAssumptions: Unit = assumptions = Nil

    /**
     * the theorem that is being proved (paritally, if subproof) by this proof.
     *
     * @return The theorem
     */
    def owningTheorem: THM

    /**
     * Build an assumption-independent step once in the root proof and import it into subproofs.
     * Include the tactic identity in the key to keep different tactics' entries separate.
     */
    def cachedRootStep(key: Any)(build: (proof: Proof) => proof.ProofStep): Fact

    /**
     * Return the number of cached steps in the root proof.
     */
    def cachedRootStepCount: Int

    /**
     * A proof step, containing a high level ProofTactic and the corresponding K.SCProofStep. If the tactic produce more than one
     * step, they must be encapsulated in a subproof. Usually constructed with [[ValidProofTactic.validate]]
     *
     * @param judgement The result of the tactic
     * @param scps The corresponding [[K.SCProofStep]]
     * @param position The position of the step in the proof
     */
    case class ProofStep private (judgement: ValidProofTactic, scps: K.SCProofStep, position: Int) {
      val bot: F.Sequent = judgement.bot
      def innerBot: K.Sequent = scps.bot
      val host: Proof.this.type = Proof.this

      def tactic: ProofTactic = judgement.tactic

    }
    private object ProofStep { // TODO
      def newProofStep(judgement: ValidProofTactic): ProofStep = {
        // Resolving instantiated facts can add steps before this one.
        val imports = judgement.imports.iterator.map(sequentAndIntOfFact).toVector
        val offset = steps.size
        val scps = judgement.scps match {
          case Seq(step) =>
            if step.premises.isEmpty then step
            else mapStepPremises(step, i => if i < 0 then imports(-(i + 1))._2 else Math.addExact(offset, i))
          case _ =>
            SC.SCSubproof(
              K.SCProof(judgement.scps.toIndexedSeq, imports.map(_._1.underlying)),
              imports.map(_._2)
            )
        }
        val ps = ProofStep(judgement, scps, offset)
        addStep(ps)
        ps

      }
    }

    /**
     * A proof step can be constructed from a succesfully executed tactic
     */
    def newProofStep(judgement: ValidProofTactic): ProofStep =
      ProofStep.newProofStep(judgement)

    private def addStep(ds: ProofStep): Unit = {
      steps.addOne(ds)
    }
    private def addImport(imp: OutsideFact, seq: F.Sequent): Unit = {
      imports.addOne((imp, seq))
    }

    private def addInstantiatedFact(instFact: InstantiatedFact): Unit = {
      val step = ValidProofTactic(instFact.result, instFact.proof, Seq(instFact.fact))(using F.SequentInstantiationRule)
      newProofStep(step)
      instantiatedFacts = (instFact, steps.size - 1) :: instantiatedFacts
    }

    /**
     * Add an assumption the the proof, i.e. a formula that is automatically on the left side of the sequent.
     *
     * @param f
     */
    def addAssumption(f: F.Expr[F.Prop]): Unit = {
      if (!assumptions.contains(f)) assumptions = f :: assumptions
    }

    def addElimination(f: F.Expr[F.Prop], elim: (Int, F.Sequent) => List[K.SCProofStep]): Unit = {
      eliminations = (f, elim) :: eliminations
    }

    def addDischarge(ji: Fact): Unit = {
      val (s1, t1) = sequentAndIntOfFact(ji)
      val f = s1.right.head
      val fu = f.underlying
      addElimination(
        f,
        (i, sequent) =>
          List(
            SC.Cut((sequent.underlying -<< fu) ++ (s1.underlying ->> fu), t1, i, fu)
          )
      )
    }

    // Getters

    /**
     * Favour using getSequent when applicable.
     * @return An immutable snapshot of validated steps in proof order.
     */
    def getSteps: IndexedSeq[ProofStep] = steps.toVector

    /**
     * Favour using getSequent when applicable.
     * @return An immutable snapshot of imports in their original index order.
     */
    def getImports: IndexedSeq[(OutsideFact, F.Sequent)] = imports.toVector

    /**
     * Return imported facts in their original index order.
     */
    def importedFacts: IndexedSeq[OutsideFact] = imports.iterator.map(_._1).toVector

    /**
     * @return The list of formulas that are assumed for the reminder of the proof.
     */
    def getAssumptions: List[F.Expr[F.Prop]] = assumptions

    /**
     * Produce the low level [[K.SCProof]] corresponding to the proof.
     * Automatically eliminates any formula in the discharges that is still left
     * of the sequent.
     *
     * @throws NoSuchElementException if the proof has no steps
     *
     * @return
     */
    def toSCProof: K.SCProof = {
      var bot = steps.last.bot
      val finalSteps = new scala.collection.immutable.VectorBuilder[SC.SCProofStep]
      finalSteps.sizeHint(steps.size)
      steps.foreach(step => finalSteps.addOne(step.scps))
      eliminations.foreach { (f, elim) =>
        elim(finalSteps.size - 1, bot).foreach(finalSteps.addOne)
        bot = bot -<< f
      }
      K.SCProof(finalSteps.result(), imports.iterator.map(_._2.underlying).toVector)
    }

    def currentSCProof: K.SCProof =
      K.SCProof(steps.iterator.map(_.scps).toVector, imports.iterator.map(_._2.underlying).toVector)

    /**
     * For a fact, returns the sequent that the fact proove and the position of the fact in the proof.
     *
     * @param fact Any fact, possibly instantiated, belonging to the proof
     * @return its proven sequent and position
     */
    def sequentAndIntOfFact(fact: Fact): (F.Sequent, Int) = fact match {
      case i: Int =>
        (
          if (i >= 0)
            if (i >= steps.size) throw new IndexOutOfBoundsException(s"index $i is out of bounds of the steps Seq")
            else steps(i).bot
          else {
            val i2 = -(i + 1)
            if (i2 >= imports.size) throw new IndexOutOfBoundsException(s"index $i is out of bounds of the imports Seq")
            else imports(-i - 1)._2
          },
          i
        )
      case ds: ProofStep => (ds.bot, ds.position)
      case instFact: InstantiatedFact =>
        val r = instantiatedFacts.find(instFact == _._1)
        r match {
          case Some(value) => (instFact.result, value._2)
          case None =>
            addInstantiatedFact(instFact)
            (instFact.result, steps.size - 1)
        }
      case justification: JUSTIFICATION =>
        val index = justificationIndices.getOrElseUpdate(
          justification, {
            addImport(justification, justification.statement)
            -imports.size
          }
        )
        (justification.statement, index)
      case of: OutsideFact @unchecked =>
        val r = imports.reverseIterator.indexWhere(of == _._1)
        if (r != -1) {
          (imports(imports.size - r - 1)._2, r - imports.size)
        } else {
          val r2 = sequentOfOutsideFact(of)
          addImport(of, r2)
          (r2, -imports.size)
        }
    }

    def sequentOfFact(fact: Fact): F.Sequent = fact match {
      case i: Int =>
        if (i >= 0)
          if (i >= steps.size) throw new IndexOutOfBoundsException(s"index $i is out of bounds of the steps Seq")
          else steps(i).bot
        else {
          val i2 = -(i + 1)
          if (i2 >= imports.size) throw new IndexOutOfBoundsException(s"index $i is out of bounds of the imports Seq")
          else imports(-i - 1)._2
        }
      case ds: ProofStep => ds.bot
      case instfact: InstantiatedFact => instfact.result
      case of: OutsideFact @unchecked => sequentOfOutsideFact(of)
    }

    def sequentOfOutsideFact(of: OutsideFact): F.Sequent

    def getSequent(f: Fact): F.Sequent = sequentOfFact(f)

    /**
     * Unsafely peek at the most recent step of the proof.
     *
     * @throws java.util.NoSuchElementException if the proof has no steps yet
     */
    def mostRecentStep: ProofStep = steps.lastOption.getOrElse {
      throw new NoSuchElementException("mostRecentStep called on empty proof.")
    }

    /**
     * The number of steps in the proof. This is not the same as the number of steps in the corresponding [[K.SCProof]].
     * This also does not count the number of steps in the subproof.
     *
     * @return
     */
    def length: Int = steps.size

    /**
     * The set of symbols that can't be instantiated because they are free in an assumption.
     */
    def lockedSymbols: Set[F.Variable[?]] = assumptions.toSet.flatMap(f => f.freeVars.toSet)

    /**
     * Used to "lift" the type of a justification when the compiler can't infer it.
     */
    def asOutsideFact(j: JUSTIFICATION): OutsideFact

    def depth: Int =
      (this: @unchecked) match {
        case p: Proof#InnerProof => 1 + p.parent.depth
        case _: BaseProof => 0
      }

    /**
     * Create a subproof inside the current proof. The subproof will have the same assumptions as the current proof.
     * Can have a goal known in advance (usually for a user-written subproof) or not (usually for a tactic-generated subproof).
     */
    def newInnerProof(possibleGoal: Option[F.Sequent]) = new InnerProof(possibleGoal)
    final class InnerProof(val possibleGoal: Option[F.Sequent]) extends Proof(this.getAssumptions) {
      val parent: Proof.this.type = Proof.this
      val owningTheorem: THM = parent.owningTheorem
      type OutsideFact = parent.Fact
      override inline def asOutsideFact(j: JUSTIFICATION): OutsideFact = parent.asOutsideFact(j)

      def cachedRootStep(key: Any)(build: (proof: Proof) => proof.ProofStep): Fact =
        parent.cachedRootStep(key)(build)

      def cachedRootStepCount: Int = parent.cachedRootStepCount

      override def sequentOfOutsideFact(of: parent.Fact): F.Sequent = of match {
        case j: JUSTIFICATION => j.statement
        case ds: Proof#ProofStep => ds.bot
        case _ => parent.sequentOfFact(of)
      }
    }

    /**
     * Contains the result of a tactic computing a K.SCProofTactic.
     * Can be successful or unsuccessful.
     */
    sealed abstract class ProofTacticJudgement {
      val tactic: ProofTactic
      val proof: Proof = Proof.this

      /**
       * Returns true if and only if the judgement is valid.
       */
      def isValid: Boolean = this match {
        case ValidProofTactic(_, _, _) => true
        case InvalidProofTactic(_) => false
      }

      def validate(line: sourcecode.Line, file: sourcecode.File): ProofStep = {
        this match {
          case vpt: ValidProofTactic => newProofStep(vpt)
          case ipt: InvalidProofTactic =>
            val e = lisa.utils.prooflib.ProofTacticLib.UnapplicableProofTactic(ipt.tactic, ipt.proof, ipt.message)(using line, file)
            e.setStackTrace(ipt.stack)
            throw e
        }
      }
    }

    /**
     * A Kernel Sequent Calculus proof step that has been correctly produced.
     */
    case class ValidProofTactic(bot: lisa.utils.fol.FOL.Sequent, scps: Seq[K.SCProofStep], imports: Seq[Fact])(using val tactic: ProofTactic) extends ProofTacticJudgement {}

    /**
     * A proof step which led to an error when computing the corresponding K.Sequent Calculus proof step.
     */
    case class InvalidProofTactic(message: String)(using val tactic: ProofTactic) extends ProofTacticJudgement {
      private val nstack = Throwable()
      val stack: Array[StackTraceElement] = nstack.getStackTrace.drop(2)
    }

  }

  /**
   * Top-level instance of [[Proof]] directly proving a theorem
   */
  sealed class BaseProof(val owningTheorem: THMFromProof, val possibleGoal: Option[F.Sequent]) extends Proof(Nil) {

    def this(owningTheorem: THMFromProof) = this(owningTheorem, Some(owningTheorem.statement))

    private lazy val cachedSteps = mutable.HashMap.empty[Any, ProofStep]

    def cachedRootStep(key: Any)(build: (proof: Proof) => proof.ProofStep): ProofStep =
      cachedSteps.getOrElseUpdate(key, build(this))

    def cachedRootStepCount: Int = cachedSteps.size

    /**
     * Return the declared goal.
     * @throws NoSuchElementException if no goal was declared
     */
    def goal: F.Sequent = possibleGoal.getOrElse(throw new NoSuchElementException("The proof has no declared goal."))
    type OutsideFact = JUSTIFICATION
    override inline def asOutsideFact(j: JUSTIFICATION): OutsideFact = j

    override def sequentOfOutsideFact(j: JUSTIFICATION): F.Sequent = j.statement

    def justifications: IndexedSeq[JUSTIFICATION] = importedFacts

    def sorryDependencies: List[JUSTIFICATION] = justifications.iterator.filter(_.withSorry).toList

  }

  /**
   * Abstract class representing theorems, axioms and different kinds of definitions. Corresponds to a [[theory.Justification]].
   */
  sealed abstract class JUSTIFICATION {

    /**
     * A pretty representation of the justification
     */
    def repr: String

    /**
     * The inner kernel justification
     */
    def innerJustification: theory.Justification

    /**
     * The sequent that the justification proves
     */
    def statement: F.Sequent

    /**
     * The complete name of the justification. Two justifications should never have the same full name. Typically, path is used to disambiguate.
     */
    def fullName: String

    /**
     * The short name of the justification (without the path).
     */
    val name: String = fullName.split("\\.").last

    /**
     * The "owning" object of the justification. Typically, the package/object in which it is defined.
     */
    val owner: String = fullName.split("\\.").dropRight(1).mkString(".")

    /**
     * Returns if the statement is unconditionaly proven or if it depends on some sorry step (including in the other justifications it relies on)
     */
    def withSorry: Boolean = innerJustification match {
      case thm: theory.Theorem => thm.withSorry
      case d: theory.Definition => false
      case ax: theory.Axiom => false
    }
  }

  /**
   * A Justification, corresponding to [[K.Axiom]]
   */
  class AXIOM(innerAxiom: theory.Axiom, val axiom: F.Expr[F.Prop], val fullName: String) extends JUSTIFICATION {
    def innerJustification: theory.Axiom = innerAxiom
    val statement: F.Sequent = F.Sequent(Set(), Set(axiom))
    if (statement.underlying != theory.sequentFromJustification(innerAxiom)) {
      throw new InvalidAxiomException("The provided kernel axiom and desired statement don't match.", name, axiom, library)
    }
    def repr: String = s" Axiom $name := $axiom"
  }

  /**
   * Introduces a new axiom in the theory.
   *
   * @param fullName The name of the axiom, including the path. Usually fetched automatically by the compiler.
   * @param axiom The axiomatized formula.
   * @return
   */
  def Axiom(using fullName: sourcecode.FullName)(axiom: F.Expr[F.Prop]): AXIOM = {
    val ax: Option[theory.Axiom] = theory.addAxiom(fullName.value, axiom.underlying)
    ax match {
      case None => throw new InvalidAxiomException("Not all symbols belong to the theory", fullName.value, axiom, library)
      case Some(value) => AXIOM(value, axiom, fullName.value)
    }
  }

  /**
   * A Justification, corresponding to [[K.FunctionDefinition]] or [[K.PredicateDefinition]]
   */
  abstract class DEFINITION(line: sourcecode.Line, file: sourcecode.File) extends JUSTIFICATION {
    def fullName: String
    def repr: String = innerJustification.repr

    def cst: F.Constant[?]
    knownDefs.update(cst, Some(this))

  }

  /**
   * Count kernel proof steps, including steps and subproof containers at every depth.
   */
  final case class ProofStatistics(kernelSize: Int)

  private def sorryDependenciesOf(imports: Iterable[theory.Justification]): List[theory.Theorem] =
    imports.collect { case theorem: theory.Theorem if theorem.withSorry => theorem }.toList

  /**
   * A checked, reusable statement with construction metadata, but no retained proof.
   */
  sealed abstract class THM extends JUSTIFICATION {
    val kind: TheoremKind
    def repr: String =
      s"  ${kind.kind2} ${name} := ${statement}${if (withSorry) " (!! Relies on Sorry)" else ""}"

    /**
     * Summarize the certificate checked during construction.
     */
    val proofStatistics: ProofStatistics

    /**
     * Report whether construction read the theorem from its binary cache.
     */
    val wasCached: Boolean

    /**
     * Record directly imported theorems that depend on an admitted step.
     */
    val sorryDependencies: List[theory.Theorem]
    val innerJustification: theory.Theorem

    /**
     * A pretty representation of the goal of the theorem
     */
    def prettyGoal: String = s"${statement}"
  }
  object THM {

    /**
     * Standard way to construct a theorem using a high level proof.
     *
     * @param om The output manager, available in any file extending [[lisa.utils.BasicMain]]
     * @param statement The statement of the theorem
     * @param fullName The full name of the theorem, including the path. Usually fetched automatically by the compiler.
     * @param line The line at which the theorem is defined. Usually fetched automatically by the compiler. Used for error reporting
     * @param file The file in which the theorem is defined. Usually fetched automatically by the compiler. Used for error reporting
     * @param kind The kind of theorem (Theorem, Lemma, Corollary)
     * @param computeProof The proof computation. The proof is built by adding proof steps to the proof object. The proof object is an impicit argument of computeProof,
     * @see <a href="https://docs.scala-lang.org/scala3/reference/contextual/context-functions.html">Context Functions in Scala</a>
     * @return
     */
    def apply(using om: OutputManager)(statement: F.Sequent, fullName: String, line: Int, file: String, kind: TheoremKind)(computeProof: Proof ?=> Unit) =
      // Keep the callback constructor-only by adapting the contextual API here.
      THMFromProof(Some(statement), fullName, line, file, kind)(proof => {
        computeProof(using proof)
        statement
      })

    /**
     * Infer a named theorem's statement from its proof construction.
     */
    private[prooflib] def infer(using om: OutputManager)(fullName: String, line: Int, file: String, kind: TheoremKind)(computeProof: Proof ?=> F.Sequent): THM =
      THMFromProof(None, fullName, line, file, kind)(proof => computeProof(using proof))

    /**
     * Wrap a checked kernel theorem with its construction metadata.
     *
     * @param om The output manager, available in any file extending [[lisa.utils.BasicMain]]
     * @param statement The statement of the theorem
     * @param fullName The full name of the theorem, including the path/package.
     * @param kind The kind of theorem (Theorem, Lemma, Corollary)
     * @param innerThm The inner theorem, coming from the kernel
     * @param proofStatistics Statistics of the checked certificate
     * @param wasCached Whether the certificate was read from the binary cache
     * @param sorryDependencies Direct imported theorem dependencies that rely on Sorry
     */
    def fromKernel(using
        om: OutputManager
    )(
        statement: F.Sequent,
        fullName: String,
        kind: TheoremKind,
        innerThm: theory.Theorem,
        proofStatistics: ProofStatistics,
        wasCached: Boolean,
        sorryDependencies: List[theory.Theorem]
    ) =
      THMFromKernel(statement, fullName, kind, innerThm, proofStatistics, wasCached, sorryDependencies)

    /**
     * Construct a theorem (both in the kernel and high level) from a proof.
     *
     * @param om The output manager, available in any file extending [[lisa.utils.BasicMain]]
     * @param statement The statement of the theorem
     * @param fullName The full name of the theorem, including the path/package.
     * @param kind The kind of theorem (Theorem, Lemma, Corollary)
     * @param getProof The kernel proof.
     * @param justifs low level justifications used to justify the proof's imports
     * @param cacheImports Supply frontend owners for imports when writing the binary cache.
     * @return
     */
    def fromSCProof(using
        om: OutputManager
    )(
        statement: F.Sequent,
        fullName: String,
        kind: TheoremKind,
        getProof: () => K.SCProof,
        justifs: Seq[theory.Justification],
        cacheImports: Seq[JUSTIFICATION] = Seq.empty
    ): THM =
      import lisa.utils.Serialization.*
      val cached = if library._withCache then oneProofFromFile("cache/" + fullName, theory, Some(fullName -> statement.underlying)) else None
      val (theorem, proof, imports) = cached.getOrElse {
        val proof = concludeProof(statement.underlying, getProof())
        theory.theorem(fullName, statement.underlying, proof, justifs) match {
          case K.Judgement.ValidJustification(just) =>
            if library._withCache then
              require(cacheImports.map(_.innerJustification) == justifs, "Supply frontend imports for cached generated proofs")
              thmsToFile("cache/" + fullName, theory, List((fullName, flattenProof(proof), cacheImports.iterator.map(j => (j.owner, j.innerJustification)).toList)))
            (just, proof, justifs.toList)
          case wrongJudgement: K.Judgement.InvalidJustification[?] =>
            om.lisaThrow(
              LisaException.InvalidKernelJustificationComputation(
                "The proof was rejected by LISA's logical kernel. ",
                wrongJudgement,
                None
              )
            )
        }
      }
      fromKernel(statement, fullName, kind, theorem, ProofStatistics(proof.totalLength), cached.isDefined, sorryDependenciesOf(imports))

  }

  /**
   * A theorem that was produced from a kernel theorem and not from a high level proof. See [[THM.fromKernel]].
   * Those are typically theorems imported from another tool, or from serialization.
   */
  class THMFromKernel(using om: OutputManager)(
      val statement: F.Sequent,
      val fullName: String,
      val kind: TheoremKind,
      innerThm: theory.Theorem,
      val proofStatistics: ProofStatistics,
      val wasCached: Boolean,
      val sorryDependencies: List[theory.Theorem]
  ) extends THM {

    val innerJustification: theory.Theorem = innerThm
    assert(innerThm.name == fullName)

    val goal: F.Sequent = statement

  }

  /**
   * Construct and check a theorem without retaining its builder or proof callback.
   */
  class THMFromProof(using @scala.annotation.constructorOnly om: OutputManager)(private val declaredStatement: Option[F.Sequent], val fullName: String, line: Int, file: String, val kind: TheoremKind)(
      @scala.annotation.constructorOnly computeProof: Proof => F.Sequent
  ) extends THM {

    override def prettyGoal: String = declaredStatement.fold(s"Inferred conclusion of $fullName")(_.toString)

    import lisa.utils.Serialization.*
    val (innerJustification, statement, proofStatistics, sorryDependencies, wasCached) =
      if declaredStatement.nonEmpty && library._draft.nonEmpty && library._draft.get.value != file
      then // if the draft option is activated, and the theorem is not in the file where the draft option is given, then we replace the proof by sorry
        val goal = declaredStatement.get
        theory.theorem(fullName, goal.underlying, SCProof(SC.Sorry(goal.underlying)), IndexedSeq.empty) match {
          case K.Judgement.ValidJustification(just) =>
            (just, goal, ProofStatistics(1), Nil, false)
          case wrongJudgement: K.Judgement.InvalidJustification[?] =>
            om.lisaThrow(
              LisaException.InvalidKernelJustificationComputation(
                "The final proof was rejected by LISA's logical kernel. This may be due to a faulty proof computation or lack of verification by a proof tactic.",
                wrongJudgement,
                None
              )
            )
        }
      else
        // Inferred statements must be constructed before a cache can be checked against them.
        val loaded = if library._withCache then declaredStatement.flatMap(goal => oneProofFromFile("cache/" + fullName, theory, Some(fullName -> goal.underlying))) else None
        loaded match
          case Some((theorem, certificate, imports)) =>
            (theorem, declaredStatement.get, ProofStatistics(certificate.totalLength), sorryDependenciesOf(imports), true)
          case None =>
            val (theorem, conclusion, statistics, dependencies) = prove(computeProof)
            (theorem, conclusion, statistics, dependencies, false)

    library.last = Some(this)

    /**
     * Construct the kernel theorem from the high level proof
     */
    private def prove(computeProof: Proof => F.Sequent)(using om: OutputManager): (theory.Theorem, F.Sequent, ProofStatistics, List[theory.Theorem]) = {
      val proof = new BaseProof(this, declaredStatement)
      val conclusion =
        try {
          computeProof(proof)
        } catch {
          case e: UserLisaException =>
            om.lisaThrow(e)
        }

      if (proof.length == 0)
      then om.lisaThrow(new UnimplementedProof(this))

      val scp = concludeProof(conclusion.underlying, proof.toSCProof)
      val justifs = proof.justifications
      theory.theorem(fullName, conclusion.underlying, scp, justifs.map(_.innerJustification)) match {
        case K.Judgement.ValidJustification(just) =>
          if library._withCache then thmsToFile("cache/" + fullName, theory, List((fullName, flattenProof(scp), justifs.iterator.map(j => (j.owner, j.innerJustification)).toList)))
          (just, conclusion, ProofStatistics(scp.totalLength), sorryDependenciesOf(justifs.map(_.innerJustification)))
        case wrongJudgement: K.Judgement.InvalidJustification[?] =>
          om.lisaThrow(
            LisaException.InvalidKernelJustificationComputation(
              "The final proof was rejected by LISA's logical kernel. This may be due to a faulty proof computation or lack of verification by a proof tactic.",
              wrongJudgement,
              Some(proof)
            )
          )
      }

    }

  }

  given thmConv: Conversion[library.THM, theory.Theorem] = _.innerJustification

  trait TheoremKind {
    val kind2: String

    def apply(using om: OutputManager, name: sourcecode.FullName, line: sourcecode.Line, file: sourcecode.File)(statement: F.Sequent)(computeProof: Proof ?=> Unit): THM = {
      val s = library.contextHypotheses.getOrElse(file, Set.empty).foldLeft(statement)(_ +<< _)
      val thm = THM(s, name.value, line.value, file.value, this)(computeProof)
      if this != InternalStatement then show(thm)
      thm
    }

  }

  /**
   * A "Theorem" kind of theorem, by opposition with a lemma or corollary. The difference is that theorem are always printed when a file defining one is run.
   */
  object Theorem extends TheoremKind { val kind2: String = "Theorem" }

  /**
   * Lemmas are like theorems, but are conceptually less importants and are not printed when a file defining one is run.
   */
  object Lemma extends TheoremKind { val kind2: String = "Lemma" }

  /**
   * Corollaries are like theorems, but are conceptually less importants and are not printed when a file defining one is run.
   */
  object Corollary extends TheoremKind { val kind2: String = "Corollary" }

  /**
   * Internal statements are internally produced theorems, for example as intermediate step in definitions.
   */
  object InternalStatement extends TheoremKind {
    val kind2: String = "Internal, automatically produced"

    /**
     * Infer a named internal theorem's conclusion from its body; do not use `thesis` in that body.
     */
    def infer(using om: OutputManager, name: sourcecode.FullName, line: sourcecode.Line, file: sourcecode.File)(computeProof: Proof ?=> F.Sequent): THM =
      THM.infer(name.value, line.value, file.value, this)(computeProof)
  }

}

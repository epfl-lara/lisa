package lisa.automation.superposition
package bench

import lisa.automation.Problem
import lisa.automation.clausification.CertifiedClausifier
import lisa.automation.clausification.Clausification.GeneratedNames
import lisa.automation.clausification.Clausification.HeapLimitExceeded
import lisa.automation.clausification.UncertifiedClausifier
import lisa.automation.{ProofSyntax => K}
import lisa.tptp.KernelParser.problemToKernel
import lisa.tptp.KernelParser.strictMapAtom
import lisa.tptp.KernelParser.strictMapTerm
import lisa.tptp.KernelParser.strictMapVariable

import java.io.File
import scala.util.Failure
import scala.util.Success
import scala.util.Try
import scala.util.control.NonFatal

import BenchUtil.withTimeout

/**
 * Runs one strategy on one problem. All benchmark entry points use this pipeline.
 */
private[bench] final class ProblemWorker(f: File, cfg0: BenchConfig, emit: BenchmarkResult => Unit = _ => ()):
  private val initial = cfg0.observation(if cfg0.problemName.nonEmpty then cfg0.problemName else f.getName)
  private val progress = new WorkerProgress(initial, emit)
  private def checkpoint(row: BenchmarkResult): Unit = progress.update(row.copy(termination = Termination.InProgress))

  def externalStop(): BenchmarkResult = progress.finish(progress.current.copy(termination = Termination.External))

  def run(outerTimeout: Boolean, captureTstp: String => Unit = _ => ()): BenchmarkResult =
    val result = evaluate(outerTimeout, captureTstp)
    progress.finish(result)

  private def evaluate(outerTimeout: Boolean, captureTstp: String => Unit): BenchmarkResult =
    if !f.exists then return initial.copy(termination = Termination.Missing)
    checkpoint(initial)
    val (parsed, cprob) =
      try
        val parsed = problemToKernel(f)(using (strictMapAtom, strictMapTerm, strictMapVariable))
        (parsed, Prover.fromTptp(parsed))
      catch
        case e @ (_: StackOverflowError | NonFatal(_)) =>
          return initial.copy(termination = Termination.Error, failure_phase = "parse", exception_class = e.getClass.getSimpleName, detail = e.toString)
    val cfg = if cfg0.wallBudget then cfg0.copy(timeoutMs = math.max(5000L, cfg0.timeoutMs - java.lang.management.ManagementFactory.getRuntimeMXBean.getUptime)) else cfg0
    val base = initial.copy(hypotheses = Some(cprob.hypotheses.size), conjecture = Some(cprob.conjecture.isDefined), search_limit_ms = Some(cfg.timeoutMs))
    if cprob.size > cfg.maxSize then base.copy(termination = Termination.Skipped, detail = s"|F|=${cprob.size} > ${cfg.maxSize}")
    else
      val limit = Option.when(outerTimeout)(cfg.timeoutMs + 5000L)
      val accepted = base.copy(outer_timeout_ms = limit)
      checkpoint(accepted)
      def solve() = solveOne(cprob, cfg, parsed, f.getName, accepted, captureTstp)
      val result = limit match
        case Some(ms) => withTimeout(ms)(solve())
        case None => Some(Try(solve()))
      result match
        case Some(Success(row)) => row
        case Some(Failure(e)) => progress.current.copy(termination = Termination.Error, failure_phase = "worker", exception_class = e.getClass.getSimpleName, detail = e.toString)
        case None => progress.finish(progress.current.copy(termination = Termination.HardTimeout))

  /**
   * A non-refutation thrown by the prover to abort the clausification it was called from.
   */
  private final class NonRefutation(val outcome: Clausal.Outcome) extends RuntimeException

  private def limitReason(stats: Option[Discount.LoopStats], opts: SearchOptions): Termination =
    stats match
      case None => Termination.UnknownSearchLimit
      case Some(s) if s.givenProcessed >= opts.maxGiven => Termination.GivenLimit
      case Some(_) => Termination.TimeLimit

  private def exported(row: BenchmarkResult, cfg: BenchConfig, name: String)(write: File => Unit): BenchmarkResult =
    cfg.proofTarget(name) match
      case None => row
      case Some(dir) =>
        def failed(e: Throwable) = row.copy(export_status = Export.Failed, failure_phase = "export", exception_class = e.getClass.getSimpleName, detail = s"proof not written: $e")
        checkpoint(row.copy(export_status = Export.Running))
        try
          write(dir)
          row.copy(export_status = Export.Completed, export_path = dir.getPath)
        catch case NonFatal(e) => failed(e)

  private def solveUncertified(cprob: Problem, cfg: BenchConfig, parsed: lisa.tptp.TptpProblem, name: String, initial: BenchmarkResult, captureTstp: String => Unit): BenchmarkResult =
    var row = initial
    var stats = Option.empty[Discount.LoopStats]
    val start = System.nanoTime()
    var searchStart = Option.empty[Long]
    def msSince(start: Long) = (System.nanoTime() - start) / 1e6
    def onClausified(): Unit =
      val now = System.nanoTime()
      row = row.copy(clausify_ms = Some((now - start) / 1e6), search = Search.Running)
      checkpoint(row)
      searchStart = Some(System.nanoTime())
    try
      val opts = cfg.opts.copy(maxMillis = cfg.timeoutMs, onStats = s => stats = Some(s))
      val result = Prover.proveTstp(cprob, opts, onClausified)
      row = row.copy(search_ms = searchStart.map(msSince))
      result match
        case Right(r) =>
          row = row.copy(search = Search.Refuted, clauses = Some(r.clauses.size))
          row = stats.fold(row)(row.withStats)
          checkpoint(row)
          if cfg.tstpOut || cfg.proof == ProofFormat.CascTstp then
            val buffer = new java.io.ByteArrayOutputStream()
            val (inputFormulas, conjecture) = Tstp.inputFormulas(parsed, cprob)
            Console.withOut(buffer) {
              Tstp.printRefutation(name, r.axioms.map(inputFormulas), conjecture, r.clauses, r.success, isCnf = parsed.spc.exists(_.contains("CNF")))
            }
            val text = buffer.toString
            row = exported(row, cfg, name)(ProofExport.writeTstp(text, _))
            if cfg.tstpOut then captureTstp(text)
        case Left(Clausal.Outcome.Saturated) => row = row.copy(search = Search.Saturated)
        case Left(Clausal.Outcome.Timeout) => row = row.copy(search = Search.LimitReached, termination = limitReason(stats, opts))
        case Left(_) => row = row.copy(search = Search.Unknown)
    catch
      case e @ (_: HeapLimitExceeded | NonFatal(_)) =>
        val phase = if row.search == Search.Refuted then "export" else if searchStart.nonEmpty then "search" else "clausification"
        row = row.copy(
          search = if phase == "search" then Search.Failed else row.search,
          termination = if e.isInstanceOf[HeapLimitExceeded] then Termination.HeapLimit else Termination.Error,
          failure_phase = phase,
          exception_class = e.getClass.getSimpleName,
          detail = e.toString,
          elapsed_ms = Option.when(phase != "export")(msSince(searchStart.getOrElse(start)))
        )
    stats.fold(row)(row.withStats)

  private def solveOne(cprob: Problem, cfg: BenchConfig, parsed: lisa.tptp.TptpProblem, name: String, initial: BenchmarkResult, captureTstp: String => Unit): BenchmarkResult =
    if !cfg.certified && !cfg.clausifyOnly then return solveUncertified(cprob, cfg, parsed, name, initial, captureTstp)
    var row = initial
    var stats = Option.empty[Discount.LoopStats]
    var searchNs = 0L
    var reconNs = 0L
    var phase = "clausification"
    val start = System.nanoTime()
    var checkpointNs = 0L
    def clausifyMs = (System.nanoTime() - start - searchNs - reconNs - checkpointNs) / 1e6
    // The clausifier resumes after the prover returns. Exclude all nested checkpoint writes.
    def publishPhase(): Unit =
      val before = System.nanoTime()
      checkpoint(stats.fold(row)(row.withStats))
      checkpointNs += System.nanoTime() - before
    def snapshot = stats.fold(row)(row.withStats)
    val prover: (Problem, Set[Int]) => K.ProofCertificate = (p, goal) =>
      row = row.copy(clauses = Some(p.imports.size), fresh_symbols = Some(freshSymbolsOf(p)))
      if cfg.clausifyOnly then
        publishPhase()
        K.ProofCertificate(IndexedSeq(K.Sorry(K.Sequent(Set.empty, Set.empty))), p.imports)
      else
        phase = "search"
        row = row.copy(search = Search.Running)
        publishPhase()
        val ss = System.nanoTime()
        val (prepared, outcome) =
          try
            val prepared = Clausal.prepare(p)
            val result = Clausal.refute(
              prepared.work,
              cfg.opts.copy(maxMillis = cfg.timeoutMs, onStats = s => stats = Some(s)),
              symbolVars = prepared.symbolVars,
              discharge = prepared.abs.dischargeSubst,
              goal = goal
            )
            (prepared, result)
          finally searchNs += System.nanoTime() - ss
        row = row.copy(search_ms = Some(searchNs / 1e6))
        outcome match
          case s: Clausal.Outcome.Success =>
            phase = "reconstruction"
            row = row.copy(search = Search.Refuted, certificate = Certificate.Running)
            publishPhase()
            val rs = System.nanoTime()
            val reconstructed =
              try Clausal.composeProof(s.reconstructKernelProof, prepared.orig)
              finally reconNs += System.nanoTime() - rs
            row = row.copy(reconstruct_ms = Some(reconNs / 1e6))
            publishPhase()
            phase = "clausification"
            reconstructed
          case other => throw new NonRefutation(other)
    val proof =
      try
        if cfg.certified then Prover.preprocessKernel(cprob, cfg.opts)(CertifiedClausifier.certifyClausalGoal(_, prover, cfg.clausifier))
        else UncertifiedClausifier.uncertifyClausal(cprob, p => prover(p, Set.empty))
      catch
        case nr: NonRefutation =>
          val r = snapshot.copy(clausify_ms = Some(clausifyMs))
          return nr.outcome match
            case Clausal.Outcome.Saturated => r.copy(search = Search.Saturated)
            case Clausal.Outcome.Timeout => r.copy(search = Search.LimitReached, termination = limitReason(stats, cfg.opts))
            case _ => r.copy(search = Search.Unknown)
        case e @ (_: HeapLimitExceeded | NonFatal(_)) =>
          val elapsed = phase match
            case "search" => searchNs / 1e6
            case "reconstruction" => reconNs / 1e6
            case _ => clausifyMs
          return snapshot.copy(
            termination = if e.isInstanceOf[HeapLimitExceeded] then Termination.HeapLimit else Termination.Error,
            search = if phase == "search" then Search.Failed else row.search,
            certificate = if phase != "search" then Certificate.Failed else row.certificate,
            elapsed_ms = Some(elapsed),
            failure_phase = phase,
            exception_class = e.getClass.getSimpleName,
            detail = e.toString
          )
    row = snapshot.copy(certificate = Certificate.Completed, clausify_ms = Some(clausifyMs))
    checkpoint(row)
    row = row.withMetrics(ProofMetrics.of(proof))
    if !cfg.clausifyOnly then row = exported(row, cfg, name)(ProofExport.writeKernel(cfg.proof, name, proof, _))
    if !cfg.check then return row
    row = row.copy(kernel_check = Check.Running)
    checkpoint(row)
    val cs = System.nanoTime()
    val judgement =
      try proof.check
      catch
        case NonFatal(e) =>
          return row.copy(
            termination = Termination.Error,
            kernel_check = Check.Failed,
            elapsed_ms = Some((System.nanoTime() - cs) / 1e6),
            failure_phase = "check",
            exception_class = e.getClass.getSimpleName,
            detail = Seq(row.detail, e.toString).filter(_.nonEmpty).mkString("; ")
          )
    val checkedMs = Some((System.nanoTime() - cs) / 1e6)
    judgement match
      case Right(thm) => row.copy(kernel_check = Check.Passed, check_ms = checkedMs, uses_sorry = Some(thm.usesSorry))
      case Left(error) => row.copy(kernel_check = Check.Rejected, check_ms = checkedMs, failure_phase = "check", detail = Seq(row.detail, error.toString).filter(_.nonEmpty).mkString("; "))

  /**
   * Naming atoms and Skolem symbols in the prover's clause set, counted by the prefixes reserved in
   * `Clausification.GeneratedNames`, so that both clausifiers are measured the same way.
   */
  private def freshSymbolsOf(p: Problem): Int =
    val prefixes = Set(GeneratedNames.namingAtom, GeneratedNames.skolemFun)
    p.imports.iterator
      .flatMap(s => s.left.iterator ++ s.right.iterator)
      .flatMap(_.freeVariables)
      .collect { case v if prefixes(v.id.name) => v.id }
      .toSet
      .size

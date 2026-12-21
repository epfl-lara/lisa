package lisa.automation.superposition
package bench

import java.io.File
import scala.util.Failure
import scala.util.Success
import scala.util.Try
import scala.util.Using
import scala.util.control.NonFatal

import BenchConfig.parse

/**
 * Run one benchmark worker, collect raw rows for a list, or replay saved proofs.
 */
object FofEvaluation:
  private val problems = new ProblemList("tptp-eligible-fof.txt", Some("TPTP_FOF_LIST"))

  def allProblems: Vector[String] = problems.all

  /**
   * A reproducible sample of `n` problems drawn with `seed`; an `n` past the list returns all of it.
   */
  def sample(n: Int = 100, seed: Long = 42): Vector[String] = problems.sample(n, seed)

  def main(args: Array[String]): Unit = args.toSeq match
    case "solve1" +: file +: rest => solveChild(file, rest)
    case "sample" +: rest =>
      sample(rest.lift(0).map(_.toInt).getOrElse(100), rest.lift(1).map(_.toLong).getOrElse(42L)).foreach(println)
    case "check" +: dirs => checkProofs(dirs)
    case Seq("replay", root, output) => ReplayProofs.run(new File(root).toPath, new File(output).toPath)
    case "replay" +: _ => sys.error("usage: replay <worker-output-directory> <new-report.csv>")
    case "one" +: file +: outDir +: rest => runOne(file, outDir, parse(rest))
    case "files" +: list +: rest => runFiles(list, parse(rest).withListProofDir)
    case rest if rest.forall(_.contains('=')) => benchmark(parse(rest).withListProofDir)
    case _ => sys.error("usage: FofEvaluation [key=value ...] | sample | files <list> | one <problem> <dir> | solve1 <problem> | check <dir> | replay <dir> <csv>")

  /**
   * Kernel-check the serialized proofs in each directory, or in its subdirectories for a list run, and print one
   * verdict per proof.
   */
  private def checkProofs(dirs: Seq[String]): Unit =
    val found = dirs.map(new File(_)).flatMap { d =>
      if ProofExport.hasSerialized(d) then Seq(d)
      else Option(d.listFiles()).toSeq.flatten.filter(ProofExport.hasSerialized).sortBy(_.getName)
    }
    if found.isEmpty then println("no serialized proof found")
    var valid = 0
    for d <- found do
      val verdict =
        Try(ProofExport.readSerialized(d)) match
          case Failure(e) => s"UNREADABLE  ${e.getClass.getSimpleName}: ${e.getMessage}"
          case Success((name, proof)) =>
            try
              proof.check match
                case Right(theorem) if theorem.usesSorry => s"VALID_WITH_SORRY  $name"
                case Right(_) => valid += 1; s"VALID  $name"
                case Left(error) => s"INVALID  $name: $error"
            catch case NonFatal(e) => s"CHECK_ERR  $name: ${e.getClass.getSimpleName}: ${e.getMessage}"
      println(s"$d  $verdict")
    println(s"$valid of ${found.size} proofs valid")

  /**
   * One problem, for a cluster that schedules problems itself (StarExec): writes the CSV row into `outDir` and
   * prints the SZS status line the cluster reads. In-process, since the cluster already isolates each run and a
   * fork would put a second JVM start inside the budget.
   */
  private def runOne(file: String, outDir: String, cfg0: BenchConfig): Unit =
    val f = new File(file)
    val out = new File(outDir)
    out.mkdirs()
    val cfg = cfg0.copy(
      maxSize = Int.MaxValue,
      tstpOut = true,
      wallBudget = true,
      proofDir = Some(out.getPath),
      proofPerProblem = false
    )
    // StarExec names every benchmark `theBenchmark.p`, so `problem=` carries the real name when given.
    val name = if cfg.problemName.nonEmpty then cfg.problemName else f.getName
    cfg.logParameters()

    val worker = new ProblemWorker(f, cfg, row => WorkerProgress.write(out.toPath.resolve("result.csv"), row))
    val hook = new Thread(() => if worker.externalStop().termination == Termination.External then println(s"% SZS status Timeout for $name"))
    Runtime.getRuntime.addShutdownHook(hook)
    try
      var derivation = Option.empty[String]
      val timing = worker.run(outerTimeout = true, captureTstp = s => derivation = Some(s))
      val hasConjecture = timing.conjecture.contains(true)
      // Saturation after axiom selection cannot establish satisfiability of the original input.
      val szs = timing.verdict match
        case "REFUTED" => if hasConjecture then "Theorem" else "Unsatisfiable"
        case "TIMEOUT" | "HARD_TIMEOUT" => "Timeout"
        case _ => "GaveUp"
      if timing.termination != Termination.External then
        println(s"% SZS status $szs for $name")
        // The derivation follows the status line; only the uncertified path produces one.
        derivation.filter(_ => timing.verdict == "REFUTED").foreach(print)
    finally
      try Runtime.getRuntime.removeShutdownHook(hook)
      catch case _: IllegalStateException => () // shutdown is already running the hook

  /**
   * Draw a seeded sample and run each problem.
   */
  private def benchmark(cfg: BenchConfig): Unit =
    val tptpRoot: Option[File] = BenchUtil.tptpRootOrExplain()
    if tptpRoot.isEmpty then return
    val picked = sample(cfg.n, cfg.seed)
    println(s"list=${problems.describe} (${allProblems.size} problems), seed=${cfg.seed}, n=${picked.size}")
    run(picked, cfg.problemRoot.map(new File(_)).getOrElse(tptpRoot.get), cfg)

  /**
   * Run an explicit list of TPTP-root-relative paths, one per line, with no sampling and no size guard.
   */
  private def runFiles(listPath: String, cfg0: BenchConfig): Unit =
    val tptpRoot: Option[File] = BenchUtil.tptpRootOrExplain()
    if tptpRoot.isEmpty then return
    val all = Using(scala.io.Source.fromFile(listPath))(_.getLines().map(_.trim).filter(_.nonEmpty).toVector).get
    val paths = all.take(cfg0.limit)
    val cfg = cfg0.copy(maxSize = Int.MaxValue)
    val root = cfg.problemRoot.map(new File(_)).getOrElse(tptpRoot.get)
    println(s"files=$listPath (${paths.size} of ${all.size} problems)")
    run(paths, root, cfg)

  /**
   * Run each listed problem, resolved against `root` (the TPTP library unless `root=` said otherwise).
   */
  private def run(paths: Vector[String], root: File, cfg: BenchConfig): Unit =
    println(s"root=$root, ${BenchUtil.isolationBanner}")
    cfg.logParameters()
    val rows = paths.map(rel => solveRow(new File(root, rel), cfg).copy(problem = rel))
    cfg.csvOut.foreach(writeCsv(_, rows))

  // ── CSV ───────────────────────────────────────────────────────────────────────────────────────────────────

  /**
   * The columns every run writes, whatever it was launched to answer, so that one analysis reads them all.
   */
  private def writeCsv(path: String, rows: Seq[BenchmarkResult]): Unit =
    Using.resource(java.nio.file.Files.newBufferedWriter(new File(path).toPath)) { out =>
      out.write(BenchmarkResult.columns.mkString(","))
      out.newLine()
      rows.foreach { row =>
        out.write(row.csv)
        out.newLine()
      }
    }
    println(s"wrote ${rows.size} rows to $path")

  /**
   * A lost worker gives no evidence about which requested phases it reached.
   */
  private def unobserved(base: BenchmarkResult, reason: Termination, detail: String): BenchmarkResult =
    base.copy(
      search = Search.Unknown,
      certificate = if base.certificate == Certificate.NotRequested then Certificate.NotRequested else Certificate.Unknown,
      kernel_check = if base.kernel_check == Check.NotRequested then Check.NotRequested else Check.Unknown,
      export_status = if base.export_status == Export.NotRequested then Export.NotRequested else Export.Unknown,
      termination = reason,
      detail = detail
    )

  private def solveRow(f: File, cfg: BenchConfig): BenchmarkResult =
    val base = cfg.observation(f.getName)
    val result =
      if !f.exists then base.copy(termination = Termination.Missing)
      else if !BenchUtil.forkEnabled then new ProblemWorker(f, cfg).run(outerTimeout = true)
      else
        val args = Seq("solve1", f.getPath) ++ cfg.raw ++ Seq(s"size=${cfg.maxSize}") ++ cfg.proofDir.map("proofDir=" + _)
        val limit = cfg.timeoutMs + 5000L
        val child = BenchUtil.runForked(getClass.getName.stripSuffix("$"), args, limit)
        val observation =
          if child.timedOut || child.exitCode != 0 then
            val reason = if child.timedOut then Termination.HardTimeout else Termination.Crashed
            // A kill can truncate the final protocol line. Recover the preceding complete checkpoint.
            val row = child.stdout.reverseIterator
              .filter(_.startsWith(BenchUtil.ResultPrefix))
              .flatMap(line => Try(BenchmarkResult.fromWorkerLine(line)).toOption)
              .nextOption()
            row.fold(unobserved(base, reason, child.crashDetail))(r => r.copy(termination = reason, detail = Seq(r.detail, child.crashDetail).filter(_.nonEmpty).mkString("; ")))
          else child.resultLine.map(BenchmarkResult.fromWorkerLine).getOrElse(unobserved(base, Termination.Crashed, "worker exited without a result"))
        observation.copy(outer_timeout_ms = Some(limit))
    println(s"${f.getName}  ${result.verdict}  ${result.detail}")
    result

  private def solveChild(file: String, args: Seq[String]): Unit =
    val cfg = parse(args)
    cfg.logParameters()
    new ProblemWorker(new File(file), cfg, r => println(r.workerLine)).run(outerTimeout = false)
    ()

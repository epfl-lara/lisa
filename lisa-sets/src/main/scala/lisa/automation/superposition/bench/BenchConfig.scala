package lisa.automation.superposition
package bench

import lisa.automation.clausification.Clausification.ClausifierOptions
import lisa.automation.clausification.Clausification.Distribute
import lisa.automation.clausification.Clausification.Nnf
import lisa.automation.clausification.Clausification.Prenex

import java.io.File

/**
 * One run's settings. `seed`/`n` choose the sample, `timeoutMs` and `opts.maxGiven` bound each problem,
 * `maxSize` skips problems whose summed formula size would blow up clausification, and `certified` picks
 * the clausifier. `raw` is the command line that produced this, handed to a forked child unchanged.
 */
final case class BenchConfig(
    runId: String = "",
    repetition: Int = 1,
    seed: Long = 42,
    n: Int = 100,
    timeoutMs: Long = 15000L,
    maxSize: Int = 50000,
    limit: Int = Int.MaxValue, //  truncate the problem list, for dry runs
    clausifyOnly: Boolean = false, //  clausify and check that derivation, but do not search
    // Run the kernel check, which `timeoutMs` does not bound. Off, `uses_sorry` is false because nothing looked.
    check: Boolean = true,
    clausifier: ClausifierOptions = ClausifierOptions(),
    certified: Boolean = true,
    opts: SearchOptions = SearchOptions(maxGiven = 100000),
    // Where the listed problems live, if not the TPTP library (e.g. the scrambled CASC copies). `$TPTP` is
    // still required to resolve `include`s.
    problemRoot: Option[String] = None,
    // The CSV's `problem` column, when the file name is not the problem's (StarExec's `theBenchmark.p`).
    problemName: String = "",
    dataset: String = "", //   the CSV's `dataset` column, set by the driver
    configName: String = "", //  the CSV's `config` column, naming this point of the matrix
    strategy: String = "", //  the CSV's `strategy` column, empty for a single-strategy run
    csvOut: Option[String] = None,
    // Print the TSTP derivation, as CASC wants. Set only by the single-problem entry point.
    tstpOut: Boolean = false,
    // Count `timeoutMs` from JVM start rather than from the search. Set only where one JVM handles one problem.
    wallBudget: Boolean = false,
    // The format refutations are written in, and where: `proofDir` itself, or one subdirectory per problem.
    proof: ProofFormat = ProofFormat.NoProof,
    proofDir: Option[String] = None,
    proofPerProblem: Boolean = true,
    raw: Seq[String] = Nil
):
  def observation(name: String): BenchmarkResult =
    BenchmarkResult(
      dataset = dataset,
      problem = name,
      config = configName,
      strategy = strategy,
      run_id = runId,
      repetition = repetition,
      requested_timeout_ms = Some(timeoutMs),
      search_limit_ms = Option.unless(wallBudget)(timeoutMs),
      max_given = Some(opts.maxGiven),
      max_input_size = Some(maxSize),
      certificate = if certified || clausifyOnly then Certificate.NotStarted else Certificate.NotRequested,
      kernel_check = if (certified || clausifyOnly) && check then Check.NotStarted else Check.NotRequested,
      export_status = if proof == ProofFormat.NoProof then Export.NotRequested else Export.NotStarted,
      export_format = if proof == ProofFormat.NoProof then "" else proof.name
    )

  def mode: String = if certified then "certified" else "uncertified"

  def logParameters(): Unit =
    def fields(options: Product) = options.productElementNames.zip(options.productIterator)
    val search = fields(opts).collect {
      // The worker supplies its own deadline and stats callback. SInE has named settings of its own.
      case (key, value) if key != "maxMillis" && key != "onStats" && key != "sine" => s"$key=$value"
    }
    val sine = opts.sine.fold("sine=off")(s => fields(s).map((k, v) => s"sine.$k=$v").mkString("sine=on ", " ", ""))
    val strategyName = if strategy.isEmpty then "default" else strategy
    println(
      s"% parameters strategy=$strategyName mode=$mode clausifyOnly=$clausifyOnly check=${check && (certified || clausifyOnly)} proof=${proof.name} requestedTimeoutMs=$timeoutMs maxSize=$maxSize"
    )
    if certified then println("% clausifier " + fields(clausifier).map((k, v) => s"$k=$v").mkString(" "))
    println("% search " + (search ++ Iterator.single(sine)).mkString(" "))

  /**
   * The directory a refutation of problem file `name` is written to, if any.
   */
  def proofTarget(name: String): Option[File] =
    if proof == ProofFormat.NoProof then None
    else
      val dir = new File(proofDir.getOrElse("proofs"))
      Some(if proofPerProblem then new File(dir, name.stripSuffix(".p")) else dir)

  /**
   * Select the proof rules required by the output format and validate the pipeline options.
   */
  def validated: BenchConfig =
    if proof.fromKernel && (!certified || clausifyOnly) then sys.error(s"proof=${proof.name} needs mode=cert and a search")
    if proof == ProofFormat.CascTstp && certified then sys.error("proof=casc-tstp needs mode=uncert")
    if proof == ProofFormat.ScTptp then
      if opts.orthologic then sys.error("proof=sc-tptp needs orthologic=off")
      copy(clausifier = clausifier.copy(nnf = Nnf.Primitive, distribute = Distribute.Primitive))
    else this

  /**
   * The default proof directory of a list run: beside its CSV.
   */
  def withListProofDir: BenchConfig =
    if proof == ProofFormat.NoProof || proofDir.isDefined then this
    else copy(proofDir = Some(csvOut.fold("proofs")(_.stripSuffix(".csv") + "-proofs")))

object BenchConfig:
  /**
   * Parse `key=value` arguments. Recognised keys: `seed`, `n`, `timeout`, `given`, `size`, `mode` (`cert` or
   * `uncert`), `proof` and `proofDir`, and any search flag named by [[withFlag]], each taking `on`/`off`.
   */
  def parse(args: Seq[String]): BenchConfig =
    args
      .foldLeft(BenchConfig(raw = args)) { (c, arg) =>
        val (key, value) = arg.span(_ != '=') match { case (k, v) => (k, v.drop(1)) }
        def flag: Boolean = value.toLowerCase match
          case "on" | "true" | "1" => true
          case "off" | "false" | "0" => false
          case other => sys.error(s"'$key' takes on|off, got '$other'")
        key match
          case "runId" => c.copy(runId = value)
          case "repetition" => c.copy(repetition = value.toInt)
          case "seed" => c.copy(seed = value.toLong)
          case "n" => c.copy(n = value.toInt)
          case "timeout" => c.copy(timeoutMs = value.toLong)
          case "given" => c.copy(opts = c.opts.copy(maxGiven = value.toInt))
          case "size" => c.copy(maxSize = value.toInt)
          case "limit" => c.copy(limit = value.toInt)
          case "clausifyOnly" => c.copy(clausifyOnly = flag)
          case "check" => c.copy(check = flag)
          case "prenex" =>
            c.copy(clausifier = c.clausifier.copy(prenex = value.toLowerCase match
              case "deconstruct" => Prenex.Deconstruct
              case "rewrite" => Prenex.Rewrite
              case other => sys.error(s"prenex takes deconstruct|rewrite, got '$other'")))
          case "threshold" => c.copy(clausifier = c.clausifier.copy(threshold = value.toInt))
          case "distribute" =>
            c.copy(clausifier = c.clausifier.copy(distribute = value.toLowerCase match
              case "weakening" => Distribute.Weakening
              case "primitive" => Distribute.Primitive
              case other => sys.error(s"distribute takes weakening|primitive, got '$other'")))
          case "mode" => c.copy(certified = value.toLowerCase != "uncert")
          // `strategy` replaces the whole option record, so it must come before any flag meant to override it.
          case "strategy" =>
            val s = Strategy.byName(value).getOrElse(sys.error(s"unknown strategy '$value'; have ${Strategy.portfolio.map(_.name).mkString(", ")}"))
            c.copy(strategy = value, opts = s.opts.copy(maxGiven = c.opts.maxGiven, maxMillis = c.opts.maxMillis))
          case "orthologic" => c.copy(opts = c.opts.copy(orthologic = flag))
          case "sine" => c.copy(opts = c.opts.copy(sine = if flag then Some(c.opts.sine.getOrElse(SineConfig())) else None))
          case "sineTol" => c.copy(opts = c.opts.copy(sine = Some(c.opts.sine.getOrElse(SineConfig()).copy(tolerance = value.toDouble))))
          case "sineDepth" => c.copy(opts = c.opts.copy(sine = Some(c.opts.sine.getOrElse(SineConfig()).copy(depth = value.toInt))))
          // The hypothesis count below which SInE keeps everything. Unlike `sineTol` and `sineDepth`, it only
          // adjusts an existing SInE configuration, so an A/B on it does not also switch selection on.
          case "sineMin" => c.copy(opts = c.opts.copy(sine = c.opts.sine.map(_.copy(minAxioms = value.toInt))))
          case "fwdUDIndex" => c.copy(opts = c.opts.copy(forwardUnitDeletionIndexThreshold = value.toInt))
          case "root" => c.copy(problemRoot = Some(value))
          case "problem" => c.copy(problemName = value)
          case "dataset" => c.copy(dataset = value)
          case "config" => c.copy(configName = value)
          case "out" => c.copy(csvOut = Some(value))
          case "proof" => c.copy(proof = ProofFormat.parse(value))
          case "proofDir" => c.copy(proofDir = Some(value))
          case _ => c.copy(opts = withFlag(c.opts, key, flag))
      }
      .validated

  /**
   * The search flags the command line can set by name. Everything else keeps its [[SearchOptions]] default.
   */
  private def withFlag(o: SearchOptions, key: String, on: Boolean): SearchOptions = key match
    case "equality" => o.copy(equality = on)
    case "superposition" => o.copy(superposition = on)
    case "fwdSubs" => o.copy(forwardSubsumption = on)
    case "bwdSubs" => o.copy(backwardSubsumption = on)
    case "fwdUD" => o.copy(forwardUnitDeletion = on)
    case "bwdUD" => o.copy(backwardUnitDeletion = on)
    case "fwdSR" => o.copy(forwardSubsumptionResolution = on)
    case "bwdSR" => o.copy(backwardSubsumptionResolution = on)
    case "fwdDemod" => o.copy(forwardDemodulation = on)
    case "bwdDemod" => o.copy(backwardDemodulation = on)
    case "cond" => o.copy(condensation = on)
    case "genSimplify" => o.copy(forwardSimplifyAtGeneration = on)
    case other => sys.error(s"unknown option '$other'")

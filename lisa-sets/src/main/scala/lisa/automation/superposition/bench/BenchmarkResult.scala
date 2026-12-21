package lisa.automation.superposition.bench

import java.nio.charset.StandardCharsets.UTF_8
import java.util.Base64

enum Search:
  case NotReached, Running, Refuted, Saturated, LimitReached, Failed, Unknown
enum Certificate:
  case NotRequested, NotStarted, Running, Completed, Failed, Unknown
enum Check:
  case NotRequested, NotStarted, Running, Passed, Rejected, Failed, Unknown
enum Export:
  case NotRequested, NotStarted, Running, Completed, Failed, Unknown
enum Termination:
  case InProgress, Completed, TimeLimit, GivenLimit, UnknownSearchLimit, HardTimeout, HeapLimit, Interrupted, Crashed, External, Error, Missing, Skipped

/**
 * One observation as last reported by a worker. Empty measurements mean unavailable.
 */
final case class BenchmarkResult(
    dataset: String = "",
    problem: String = "",
    config: String = "",
    strategy: String = "",
    run_id: String = "",
    repetition: Int = 1,
    search: Search = Search.NotReached,
    certificate: Certificate = Certificate.NotRequested,
    kernel_check: Check = Check.NotRequested,
    export_status: Export = Export.NotRequested,
    termination: Termination = Termination.Completed,
    failure_phase: String = "",
    exception_class: String = "",
    detail: String = "",
    export_format: String = "",
    export_path: String = "",
    hypotheses: Option[Int] = None,
    conjecture: Option[Boolean] = None,
    clausify_ms: Option[Double] = None,
    search_ms: Option[Double] = None,
    reconstruct_ms: Option[Double] = None,
    check_ms: Option[Double] = None,
    elapsed_ms: Option[Double] = None,
    given_count: Option[Int] = None,
    derived: Option[Int] = None,
    peak_active: Option[Int] = None,
    peak_passive: Option[Int] = None,
    clauses: Option[Int] = None,
    fresh_symbols: Option[Int] = None,
    proof_steps: Option[Int] = None,
    raw_size: Option[Long] = None,
    shared_size: Option[Long] = None,
    max_sequent: Option[Long] = None,
    imports: Option[Int] = None,
    uses_sorry: Option[Boolean] = None,
    requested_timeout_ms: Option[Long] = None,
    search_limit_ms: Option[Long] = None,
    outer_timeout_ms: Option[Long] = None,
    max_given: Option[Int] = None,
    max_input_size: Option[Int] = None,
    schema_version: Int = 2
):
  require(repetition > 0)
  require(!Set(Check.Passed, Check.Rejected, Check.Failed, Check.Running)(kernel_check) || certificate == Certificate.Completed)
  require(check_ms.isEmpty || Set(Check.Passed, Check.Rejected)(kernel_check))
  require(uses_sorry.isEmpty || kernel_check == Check.Passed)
  require(export_status != Export.Completed || (export_path.nonEmpty && export_format.nonEmpty))
  require(elapsed_ms.isEmpty || failure_phase.nonEmpty)

  /**
   * Compatibility column for existing reports. The independent states carry the full result.
   */
  def verdict: String = termination match
    case Termination.InProgress if kernel_check == Check.Running => "UNCHECKED"
    case Termination.InProgress => "IN_PROGRESS"
    case Termination.TimeLimit | Termination.GivenLimit | Termination.UnknownSearchLimit => "TIMEOUT"
    case Termination.HardTimeout if kernel_check == Check.Running => "UNCHECKED"
    case Termination.HardTimeout => "HARD_TIMEOUT"
    case Termination.HeapLimit => "EXHAUSTED"
    case Termination.Crashed => "PROVER_CRASH"
    case Termination.Interrupted | Termination.External => "KILLED"
    case Termination.Missing => "MISSING"
    case Termination.Skipped => "SKIPPED"
    case Termination.Error =>
      failure_phase match
        case "parse" => "PARSE_ERR"
        case "check" => s"CHECK_ERR($exception_class)"
        case "reconstruction" | "search" => s"PROVER_ERR($exception_class)"
        case "clausification" => s"CLAUSIFY_ERR($exception_class)"
        case _ => s"ERROR($exception_class)"
    case Termination.Completed =>
      if kernel_check == Check.Rejected || (search == Search.Refuted && uses_sorry.contains(true)) then "BAD_PROOF"
      else if search == Search.Refuted then "REFUTED"
      else if search == Search.Saturated then "SATURATED"
      else if certificate == Certificate.Completed then "CLAUSIFIED"
      else "UNKNOWN"

  def withStats(s: lisa.automation.superposition.Discount.LoopStats): BenchmarkResult =
    copy(given_count = Some(s.givenProcessed), derived = Some(s.passiveEnqueued), peak_active = Some(s.peakActive), peak_passive = Some(s.peakPassive))

  def withMetrics(m: ProofMetrics): BenchmarkResult =
    copy(proof_steps = Some(m.steps), raw_size = Some(m.rawSize), shared_size = Some(m.sharedSize), max_sequent = Some(m.maxSequent), imports = Some(m.imports))

  def csv: String =
    val cells = productIterator.take(BenchmarkResult.columnsFor(schema_version).size - 2).map {
      case Some(value) => value.toString
      case None => ""
      case value => value.toString
    }
    (Iterator(schema_version.toString, verdict) ++ cells).map(BenchmarkResult.quote).mkString(",")

  def workerLine: String = BenchUtil.ResultPrefix + Base64.getEncoder.encodeToString(csv.getBytes(UTF_8))

object BenchmarkResult:
  val columns: Vector[String] = Vector("schema_version", "verdict") ++ BenchmarkResult().productElementNames.takeWhile(_ != "schema_version").map {
    case "given_count" => "given"
    case name => name
  }

  private val version1Columns = columns.takeWhile(_ != "requested_timeout_ms")

  def columnsFor(version: Int): Vector[String] = version match
    case 1 => version1Columns
    case 2 => columns
    case _ => throw new IllegalArgumentException(s"unknown benchmark schema $version")

  private[bench] def quote(s: String): String =
    if s.exists(",\"\r\n".contains(_)) then "\"" + s.replace("\"", "\"\"") + "\"" else s

  /**
   * Read complete CSV records, including diagnostics containing CR/LF or quotes.
   */
  def records(chars: Iterator[Char]): Iterator[Vector[String]] =
    val input = chars.buffered
    new Iterator[Vector[String]]:
      def hasNext: Boolean = input.hasNext
      def next(): Vector[String] =
        if !hasNext then throw new NoSuchElementException
        val cells = Vector.newBuilder[String]
        var more = true
        while more do
          val cell = new StringBuilder
          if input.headOption.contains('"') then
            input.next()
            var closed = false
            while !closed && input.hasNext do
              val c = input.next()
              if c != '"' then cell += c
              else if input.headOption.contains('"') then cell += input.next()
              else closed = true
            require(closed, "unterminated quoted field")
          else
            while input.hasNext && !",\r\n".contains(input.head) do
              val c = input.next()
              require(c != '"', "quote in unquoted field")
              cell += c
          cells += cell.result()
          if input.headOption.contains(',') then input.next()
          else
            if input.hasNext then
              val end = input.next()
              require(end == '\r' || end == '\n', "unexpected character after quoted field")
              if end == '\r' && input.headOption.contains('\n') then input.next()
            more = false
        cells.result()

  def fromWorkerLine(line: String): BenchmarkResult =
    require(line.startsWith(BenchUtil.ResultPrefix))
    val csv = new String(Base64.getDecoder.decode(line.stripPrefix(BenchUtil.ResultPrefix)), UTF_8)
    val rows = records(csv.iterator)
    val result = fromCells(rows.next())
    require(!rows.hasNext)
    result

  def fromCells(cells: Seq[String]): BenchmarkResult =
    val version = cells.headOption.flatMap(_.toIntOption).getOrElse(throw new IllegalArgumentException("missing benchmark schema"))
    val header = columnsFor(version)
    require(cells.size == header.size, "invalid benchmark result width")
    val row = header.zip(cells).toMap
    def optional(name: String) = row.get(name).filter(_.nonEmpty)
    val result = BenchmarkResult(
      dataset = row("dataset"),
      problem = row("problem"),
      config = row("config"),
      strategy = row("strategy"),
      run_id = row("run_id"),
      repetition = row("repetition").toInt,
      search = Search.valueOf(row("search")),
      certificate = Certificate.valueOf(row("certificate")),
      kernel_check = Check.valueOf(row("kernel_check")),
      export_status = Export.valueOf(row("export_status")),
      termination = Termination.valueOf(row("termination")),
      failure_phase = row("failure_phase"),
      exception_class = row("exception_class"),
      detail = row("detail"),
      export_format = row("export_format"),
      export_path = row("export_path"),
      hypotheses = optional("hypotheses").map(_.toInt),
      conjecture = optional("conjecture").map(_.toBoolean),
      clausify_ms = optional("clausify_ms").map(_.toDouble),
      search_ms = optional("search_ms").map(_.toDouble),
      reconstruct_ms = optional("reconstruct_ms").map(_.toDouble),
      check_ms = optional("check_ms").map(_.toDouble),
      elapsed_ms = optional("elapsed_ms").map(_.toDouble),
      given_count = optional("given").map(_.toInt),
      derived = optional("derived").map(_.toInt),
      peak_active = optional("peak_active").map(_.toInt),
      peak_passive = optional("peak_passive").map(_.toInt),
      clauses = optional("clauses").map(_.toInt),
      fresh_symbols = optional("fresh_symbols").map(_.toInt),
      proof_steps = optional("proof_steps").map(_.toInt),
      raw_size = optional("raw_size").map(_.toLong),
      shared_size = optional("shared_size").map(_.toLong),
      max_sequent = optional("max_sequent").map(_.toLong),
      imports = optional("imports").map(_.toInt),
      uses_sorry = optional("uses_sorry").map(_.toBoolean),
      requested_timeout_ms = optional("requested_timeout_ms").map(_.toLong),
      search_limit_ms = optional("search_limit_ms").map(_.toLong),
      outer_timeout_ms = optional("outer_timeout_ms").map(_.toLong),
      max_given = optional("max_given").map(_.toInt),
      max_input_size = optional("max_input_size").map(_.toInt),
      schema_version = version
    )
    require(row("verdict") == result.verdict, "inconsistent benchmark verdict")
    result

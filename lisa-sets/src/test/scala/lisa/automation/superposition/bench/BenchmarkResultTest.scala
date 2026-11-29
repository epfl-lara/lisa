package lisa.automation.superposition.bench

import org.scalatest.funsuite.AnyFunSuite

import java.nio.file.Files

class BenchmarkResultTest extends AnyFunSuite:
  test("interrupted checking preserves certificate measurements through CSV and the one-line worker protocol"):
    val row = BenchmarkResult(
      dataset = "sample",
      problem = "a.p",
      config = "cert",
      strategy = "balanced",
      run_id = "r1",
      repetition = 2,
      search = Search.Refuted,
      certificate = Certificate.Completed,
      kernel_check = Check.Running,
      export_status = Export.Completed,
      export_format = "serialized",
      export_path = "a/",
      termination = Termination.External,
      clauses = Some(0),
      proof_steps = Some(123),
      detail = "worker, \"quoted\"\r\ninterrupted\tλ"
    )
    val rows = BenchmarkResult.records((row.csv + "\r\n" + row.csv).iterator).map(BenchmarkResult.fromCells).toVector
    assert(rows == Vector(row, row))
    assert(row.workerLine.linesIterator.size == 1)
    assert(BenchmarkResult.fromWorkerLine(row.workerLine) == row)
    val cells = BenchmarkResult.columns.zip(BenchmarkResult.records(row.csv.iterator).next()).toMap
    assert(cells("check_ms").isEmpty && cells("uses_sorry").isEmpty && cells("given").isEmpty)
    assert(cells("clauses") == "0")

  test("reject impossible states, unknown schema versions and truncated records"):
    intercept[IllegalArgumentException](BenchmarkResult(kernel_check = Check.Passed))
    intercept[IllegalArgumentException](BenchmarkResult(uses_sorry = Some(false)))
    intercept[IllegalArgumentException](BenchmarkResult(check_ms = Some(0)))
    intercept[IllegalArgumentException](BenchmarkResult(export_status = Export.Completed))
    val cells = BenchmarkResult.records(BenchmarkResult().csv.iterator).next()
    intercept[IllegalArgumentException](BenchmarkResult.fromCells(cells.updated(0, "999")))
    intercept[IllegalArgumentException](BenchmarkResult.fromCells(cells.dropRight(1)))

  test("the StarExec entry distinguishes certified, unchecked, uncertified and given-limited rows"):
    val dir = Files.createTempDirectory("lisast-schema")
    val problem = dir.resolve("example.p")
    Files.writeString(problem, "fof(a,axiom, ![X]: (p(X) => q(X))).\nfof(b,axiom,p(a)).\nfof(c,conjecture,q(a)).\n")
    def run(args: String*): BenchmarkResult =
      FofEvaluation.main((Seq("one", problem.toString, dir.toString, "runId=fixture", "repetition=3") ++ args).toArray)
      val rows = BenchmarkResult.records(Files.readString(dir.resolve("result.csv")).iterator)
      assert(rows.next() == BenchmarkResult.columns)
      val result = BenchmarkResult.fromCells(rows.next())
      assert(!rows.hasNext && result.run_id == "fixture" && result.repetition == 3)
      result
    try
      val checked = run()
      assert(checked.search == Search.Refuted && checked.kernel_check == Check.Passed && checked.uses_sorry.contains(false))
      val unchecked = run("check=off")
      assert(unchecked.certificate == Certificate.Completed && unchecked.kernel_check == Check.NotRequested && unchecked.check_ms.isEmpty)
      val uncert = run("mode=uncert")
      assert(uncert.search == Search.Refuted && uncert.certificate == Certificate.NotRequested && uncert.reconstruct_ms.isEmpty)
      val bounded = run("mode=uncert", "given=0")
      assert(bounded.search == Search.LimitReached && bounded.termination == Termination.GivenLimit)
    finally
      Files.deleteIfExists(dir.resolve("result.csv"))
      Files.deleteIfExists(problem)
      Files.deleteIfExists(dir)

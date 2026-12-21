package lisa.automation.superposition.bench

import lisa.utils.SerializedProofCheck

import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardOpenOption
import scala.jdk.CollectionConverters._
import scala.util.Using
import scala.util.control.NonFatal

/**
 * Replay serialized exports beside their original one-problem observations, including downloaded StarExec pairs.
 */
private[bench] object ReplayProofs:
  def run(root: Path, output: Path): Unit =
    require(Files.isDirectory(root), s"missing worker directory: $root")
    require(output.getFileName.toString != "result.csv", "result.csv is reserved for worker observations")
    val files = Using.resource(Files.walk(root)) { paths =>
      paths.iterator.asScala.filter(p => p.getFileName.toString == "result.csv" && Files.isRegularFile(p)).toVector.sorted
    }
    val exports = files
      .map { path =>
        val records = BenchmarkResult.records(Files.readString(path).iterator)
        require(records.hasNext, s"missing header in $path")
        val header = records.next()
        require(records.hasNext, s"missing observation in $path")
        val row = BenchmarkResult.fromCells(records.next())
        require(!records.hasNext && header == BenchmarkResult.columnsFor(row.schema_version), s"expected one worker row in $path")
        path -> row
      }
      .filter { (_, row) => row.export_format == "serialized" && row.export_status == Export.Completed }
    require(exports.nonEmpty, s"no completed serialized exports under $root")

    var failed = 0
    Using.resource(Files.newBufferedWriter(output, StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) { out =>
      out.write("source_csv,dataset,problem,config,strategy,run_id,repetition,worker_check,worker_uses_sorry,replay_status,proof_name,linear_steps,imports,read_ns,check_ns,detail\n")
      for (path, row) <- exports do
        val identity = Seq(
          root.relativize(path).iterator.asScala.mkString("/"),
          row.dataset,
          row.problem,
          row.config,
          row.strategy,
          row.run_id,
          row.repetition.toString,
          row.kernel_check.toString,
          row.uses_sorry.fold("")(_.toString)
        )
        val result =
          try
            val checked = Using.resources(Files.newInputStream(path.resolveSibling("proof.trees")), Files.newInputStream(path.resolveSibling("proof.proof"))) { (trees, proofs) =>
              SerializedProofCheck.check(trees, proofs)
            }
            require(checked.size == 1, s"expected one proof, found ${checked.size}")
            val p = checked.head
            Seq("PASS", p.name, p.steps.toString, p.imports.toString, p.readNanos.toString, p.checkNanos.toString, "")
          catch
            case NonFatal(e) =>
              failed += 1
              Seq("FAIL", "", "", "", "", "", e.toString)
        out.write((identity ++ result).map(BenchmarkResult.quote).mkString(","))
        out.newLine()
    }
    println(s"Replayed ${exports.size} proofs, $failed failed. Report written to $output")
    require(failed == 0, "one or more saved proofs failed replay")

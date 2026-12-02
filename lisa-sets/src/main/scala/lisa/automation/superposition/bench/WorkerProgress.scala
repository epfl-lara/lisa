package lisa.automation.superposition.bench

import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardCopyOption
import java.util.UUID

/**
 * The timeout, JVM shutdown hook and worker can race to publish the final observation.
 */
private[bench] final class WorkerProgress(initial: BenchmarkResult, emit: BenchmarkResult => Unit):
  private var latest = initial.copy(termination = Termination.InProgress)

  def current: BenchmarkResult = synchronized(latest)

  def update(row: BenchmarkResult): Unit = synchronized {
    if latest.termination == Termination.InProgress then
      emit(row)
      latest = row
  }

  def finish(row: => BenchmarkResult): BenchmarkResult = synchronized {
    if latest.termination == Termination.InProgress then update(row)
    latest
  }

private[bench] object WorkerProgress:
  def write(target: Path, row: BenchmarkResult): Unit =
    // The StarExec collector reads as a different user. Use the same creation permissions as other worker outputs.
    val temp = Files.createFile(target.resolveSibling(s".result-${UUID.randomUUID()}.tmp"))
    try
      Files.writeString(temp, BenchmarkResult.columns.mkString(",") + "\n" + row.csv + "\n")
      Files.move(temp, target, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
    finally Files.deleteIfExists(temp)

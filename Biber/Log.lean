/-!
# What a run has to say

Errors and notes about the progress are written when they come up, and warnings at the end of a run.
-/

namespace Biber

structure Log where
  /-- What is written at once, such as `INFO - Processing section 0`. -/
  lines : Array String := #[]
  warnings : Array String := #[]
  errorCount : Nat := 0
deriving Inhabited

namespace Log

def note (log : Log) (text : String) : Log :=
  { log with lines := log.lines.push s!"INFO - {text}" }

def warn (log : Log) (text : String) : Log :=
  { log with warnings := log.warnings.push text }

def fail (log : Log) (text : String) : Log :=
  { log with lines := log.lines.push s!"ERROR - {text}", errorCount := log.errorCount + 1 }

/-- Adds what was said later. -/
def append (log later : Log) : Log where
  lines := log.lines ++ later.lines
  warnings := log.warnings ++ later.warnings
  errorCount := log.errorCount + later.errorCount

/-- Writes the warnings, and how many warnings and errors there were. -/
def finish (log : Log) : Log :=
  let { warnings, errorCount, .. } := log
  let log := { log with lines := log.lines ++ warnings.map (s!"WARN - {·}"), warnings := #[] }
  let log := if warnings.isEmpty then log else log.note s!"WARNINGS: {warnings.size}"
  if errorCount == 0 then log else log.note s!"ERRORS: {errorCount}"

end Log

end Biber

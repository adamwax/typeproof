import Std.Time

/-! The clock that a job reads. -/

namespace Tex

/-- When a job starts, and how many minutes its clock is ahead of UTC. As in TeX Live, `SOURCE_DATE_EPOCH` can give the time
instead, in seconds since the start of 1970 in UTC, so that running a job twice gives the same files. -/
def startTime (utcOffset : Int := 0) : IO (Std.Time.Timestamp × Int) := do
  match (← IO.getEnv "SOURCE_DATE_EPOCH").bind (·.toInt?) with
  | some seconds => return (.ofSecondsSinceUnixEpoch (.ofInt seconds), 0)
  | none => return (← Std.Time.Timestamp.now, utcOffset)

/-- The date and time that clocks show where they are `offset` minutes ahead of UTC. -/
def localTime (moment : Std.Time.Timestamp) (offset : Int) : Std.Time.PlainDateTime :=
  .ofWallTime (.ofTimestamp moment (.ofSeconds (.ofInt (60 * offset))))

end Tex

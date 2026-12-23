import Std.Time.Date.PlainDate

/-! Days and times of day, as people write them. -/

namespace Web

open Std.Time (PlainDate)

/-- A moment as the clocks where the browser is show it. -/
structure Moment where
  day : PlainDate
  /-- Minutes since midnight. -/
  minute : Nat
deriving Repr, DecidableEq, Inhabited

namespace Moment

/-- `time` counts milliseconds since 1970, and the clocks are `offset` minutes ahead of UTC then. -/
def of (time : Nat) (offset : Int) : Moment :=
  let minutes : Int := time / 60000 + offset
  { day := .ofEpochDay (.ofInt (minutes / 1440)), minute := (minutes % 1440).toNat }

/-- The time of day, such as 14:05, or 2:05 PM if `american`. -/
def clock (moment : Moment) (american : Bool) : String :=
  let twoDigits (number : Nat) : String := if number < 10 then s!"0{number}" else toString number
  let (hour, minute) := (moment.minute / 60, moment.minute % 60)
  if american then s!"{(hour + 11) % 12 + 1}:{twoDigits minute} {if hour < 12 then "AM" else "PM"}"
  else s!"{twoDigits hour}:{twoDigits minute}"

def weekdays : Array String :=
  #["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]

def months : Array String :=
  #["January", "February", "March", "April", "May", "June", "July", "August", "September", "October",
    "November", "December"]

/-- The day as it is called `today`, such as yesterday, 21 December, or 21 December 2025. -/
def date (moment : Moment) (today : PlainDate) (american : Bool) : String :=
  let day := moment.day
  let ago := today.toEpochDay.toInt - day.toEpochDay.toInt
  if ago = 0 then "today"
  else if ago = 1 then "yesterday"
  else
    let month := months[(day.month.val - 1).toNat]!
    let isThisYear := day.year == today.year
    if american then s!"{month} {day.day.val}{if isThisYear then "" else s!", {day.year.toInt}"}"
    else s!"{day.day.val} {month}{if isThisYear then "" else s!" {day.year.toInt}"}"

/-- The same, with the day of the week for the other days of this year: Monday 21 December. -/
def dayName (moment : Moment) (today : PlainDate) (american : Bool) : String :=
  let day := moment.day
  let date := moment.date today american
  if ["today", "yesterday"].contains date || day.year != today.year then date
  else s!"{weekdays[(day.weekday.toOrdinal.val - 1).toNat]!}{if american then "," else ""} {date}"

/-- When something happened, in few words: the time if it was today, or else the day. -/
def briefly (moment now : Moment) (american : Bool) : String :=
  if moment.day == now.day then moment.clock american else moment.date now.day american

/-- When something happened, as it is said after “changed”: today at 14:05, or on Monday 21 December. -/
def inWords (moment now : Moment) (american : Bool) : String :=
  let day := moment.dayName now.day american
  if day == "today" || day == "yesterday" then s!"{day} at {moment.clock american}" else s!"on {day}"

/-- The day on which something happened, as it is said after “made”: today, or on Monday 21 December. -/
def dayInWords (moment now : Moment) (american : Bool) : String :=
  let day := moment.dayName now.day american
  if day == "today" || day == "yesterday" then day else s!"on {day}"

end Moment

end Web

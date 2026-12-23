import Biber.Entry

/-!
# Dates

Date fields follow level 1 of the extended format of ISO 8601-2, as section 2.3.8 of biblatex's manual describes.
-/

namespace Biber.Dates

/-- A day, a month, a part of a year or a year, maybe with a time. -/
structure Point where
  year : Int
  month? : Option Nat := none
  day? : Option Nat := none
  /-- A season or a similar part of the year, as a number from 21 to 41. -/
  division? : Option Nat := none
  time? : Option (Nat × Nat × Nat) := none
  zone? : Option String := none
  isCirca : Bool := false
  isUncertain : Bool := false
  isJulian : Bool := false
deriving Inhabited

/-- One of the ends of a range. -/
inductive End
  | point (point : Point)
  /-- Written as `..`: there is no end. -/
  | open
  /-- Nothing is written: the end is not known. -/
  | unknown

structure Range where
  start : End
  stop? : Option End := none
  unspecified? : Option String := none

/-! ## Reading -/

private abbrev Reader := StateT (List Char) Option

private def character (condition : Char → Bool) : Reader Char := do
  let c :: rest ← get | failure
  guard (condition c)
  set rest
  return c

private def isNext (text : String) : Reader Bool := do
  let rest ← get
  if text.toList.isPrefixOf rest then set (rest.drop text.length); return true
  return false

private def digits (count : Nat) : Reader Nat := do
  let mut number := 0
  for _ in [0:count] do number := 10 * number + ((← character Char.isDigit).toNat - '0'.toNat)
  return number

private def expect (text : String) : Reader Unit := do
  unless ← isNext text do failure

def isLeapYear (year : Int) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

def daysIn (year : Int) (month : Nat) : Nat :=
  if month == 2 then if isLeapYear year then 29 else 28
  else if [4, 6, 9, 11].contains month then 30 else 31

private def year : Reader Int := do
  if ← isNext "Y" then
    let isNegative ← isNext "-"
    let (number, rest) := (← get).span Char.isDigit
    guard (number.length > 4)
    set rest
    let number : Nat := number.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    return if isNegative then -number else number
  let isNegative ← isNext "-"
  let number ← digits 4
  return if isNegative then -number else number

/-- `Z` or a difference such as `+01:00`. -/
private def zone? : Reader (Option String) := do
  if ← isNext "Z" then return some "Z"
  let some sign := (← get).head? | return none
  unless sign == '+' || sign == '-' do return none
  discard <| character fun _ => true
  let hours ← digits 2
  let hasMinutes := (← get).head?.any fun c => c == ':' || c.isDigit
  let minutes? ← if hasMinutes then discard <| isNext ":"; some <$> digits 2 else pure none
  guard (hours < 24 && minutes?.all (· < 60))
  let pad (n : Nat) : String := if n < 10 then s!"0{n}" else toString n
  return some (s!"{sign}{pad hours}" ++ minutes?.elim "" fun minutes => s!"\\bibtzminsep {pad minutes}")

private def time : Reader (Nat × Nat × Nat) := do
  let hour ← digits 2
  expect ":"
  let minute ← digits 2
  expect ":"
  let second ← digits 2
  if ← isNext "." then
    discard <| character Char.isDigit
    modify (·.dropWhile Char.isDigit)
  guard (hour < 24 && minute < 60 && second < 60)
  return (hour, minute, second)

private def point : Reader Point := do
  let mut point : Point := { year := ← year }
  if ← isNext "-" then
    let month ← digits 2
    if month > 20 then
      guard (month < 42)
      point := { point with division? := some month }
    else
      guard (month > 0 && month < 13)
      point := { point with month? := some month }
      if ← isNext "-" then
        let day ← digits 2
        guard (day > 0 && day <= daysIn point.year month)
        point := { point with day? := some day }
        if ← isNext "T" then point := { point with time? := some (← time) }
        point := { point with zone? := ← zone? }
  if ← isNext "~?" then return { point with isCirca := true, isUncertain := true }
  if ← isNext "%" then return { point with isCirca := true, isUncertain := true }
  if ← isNext "~" then return { point with isCirca := true }
  if ← isNext "?" then return { point with isUncertain := true }
  return point

private def run {α : Type} (reader : Reader α) (text : String) : Option α := do
  let (result, rest) ← reader.run text.toList
  guard rest.isEmpty
  return result

/-- Dates with parts that are left open, such as `199X`, are ranges. -/
private def unspecified? (text : String) : Option Range := do
  let range (start stop : Point) (what : String) : Range :=
    { start := .point start, stop? := some (.point stop), unspecified? := some what }
  let isNegative := text.startsWith "-"
  let sign (n : Nat) : Int := if isNegative then -n else n
  match (if isNegative then text.drop 1 else text.drop 0).copy.toList with
  | [a, b, 'X', 'X'] =>
    let century ← run (digits 2) (.ofList [a, b])
    return range { year := sign (100 * century) } { year := sign (100 * century + 99) } "yearincentury"
  | [a, b, c, 'X'] =>
    let decade ← run (digits 3) (.ofList [a, b, c])
    return range { year := sign (10 * decade) } { year := sign (10 * decade + 9) } "yearindecade"
  | a :: b :: c :: d :: '-' :: rest =>
    let year := sign (← run (digits 4) (.ofList [a, b, c, d]))
    let point (month : Nat) (day? : Option Nat := none) : Point := { year, month? := some month, day? }
    match rest with
    | ['X', 'X'] => return range (point 1) (point 12) "monthinyear"
    | ['X', 'X', '-', 'X', 'X'] => return range (point 1 (some 1)) (point 12 (some 31)) "dayinyear"
    | [a, b, '-', 'X', 'X'] =>
      let month ← run (digits 2) (.ofList [a, b])
      guard (month > 0 && month < 13)
      return range (point month (some 1)) (point month (some (daysIn year month))) "dayinmonth"
    | _ => failure
  | _ => failure

/-- What a date field says. The second part is whether the end of a range has a mistake, so that only its start counts. -/
def parse? (text : String) : Option (Range × Bool) := do
  let isEnd (text : String) : Option End :=
    if text.isEmpty then some .unknown else if text == ".." then some .open else (run point text).map .point
  match text.splitOn "/" with
  | [single] =>
    if let some range := unspecified? single then return (range, false)
    guard (!single.isEmpty)
    return ({ start := ← isEnd single }, false)
  | [first, last] =>
    guard (!(first.isEmpty && last.isEmpty))
    let start ← isEnd first
    match isEnd last with
    | some stop => return ({ start, stop? := some stop }, false)
    | none => return ({ start }, true)
  | _ => failure

/-! ## The Julian calendar -/

/-- The number of a day, counted from a day long ago. -/
def dayNumber (year : Int) (month day : Nat) (isJulian : Bool) : Int :=
  /- Years start in March here, so that the day that leap years add is their last one. -/
  let year := if month > 2 then year + 4800 else year + 4799
  let month := (month + 9) % 12
  let days := day + (153 * month + 2) / 5 + 365 * year + year / 4
  if isJulian then days - 32083 else days - year / 100 + year / 400 - 32045

/-- The date in the Julian calendar of a day with a number. -/
def julianDate (number : Int) : Int × Nat × Nat :=
  let c := number + 32082
  let years := (4 * c + 3) / 1461
  let days := c - 1461 * years / 4
  let month := (5 * days + 2) / 153
  let day := days - (153 * month + 2) / 5 + 1
  (years - 4800 + month / 10, (month + 3 - 12 * (month / 10)).toNat, day.toNat)

/-- Turns a day before the Gregorian calendar was used into one of the Julian calendar. -/
def Point.toJulian (point : Point) (gregorianStart : Point) : Point :=
  match point.month?, point.day? with
  | some month, some day =>
    let number := dayNumber point.year month day false
    let start := dayNumber gregorianStart.year (gregorianStart.month?.getD 1) (gregorianStart.day?.getD 1) false
    if number >= start then point else
    let (year, month, day) := julianDate number
    { point with year, month? := some month, day? := some day, isJulian := true }
  | _, _ => point

/-! ## Fields -/

private def divisions : Array String := #["spring", "summer", "autumn", "winter", "springN", "summerN", "autumnN", "winterN",
  "springS", "summerS", "autumnS", "winterS", "Q1", "Q2", "Q3", "Q4", "QD1", "QD2", "QD3", "S1", "S2"]

/-- The fields that a point in time gives, without what stands before their names. `division` is the one for its season. -/
private def Point.fields (point : Point) (division : String) : Array (String × String) :=
  let one (name : String) (value? : Option Nat) : Array (String × String) :=
    value?.toArray.map fun value => (name, toString value)
  #[("year", toString point.year)] ++ one "month" point.month? ++ one "day" point.day?
    ++ one "hour" (point.time?.map (·.1)) ++ one "minute" (point.time?.map (·.2.1)) ++ one "second" (point.time?.map (·.2.2))
    ++ (point.zone?.toArray.map fun zone => ("timezone", zone))
    ++ (point.division?.toArray.map fun number => (division, divisions[number - 21]!))

private def Point.flags (point : Point) : DateFlags where
  isCirca := point.isCirca
  isUncertain := point.isUncertain
  isJulian := point.isJulian
  era? := some (if point.year > 0 then "ce" else "bce")

/-- The fields for a date field, whose name is `prefix_` with `date` after it, and what else is known about the date. -/
def Range.fields (range : Range) (prefix_ division : String) : Array (String × String) × DateInfo :=
  let ofEnd (name : String) : End → Array (String × String) × DateFlags
    | .point point => ((point.fields division).map fun (part, value) => (name ++ part, value), point.flags)
    | .open => (#[(name ++ "year", "")], {})
    | .unknown => (#[(name ++ "year", "")], { isUnknown := true })
  let (fields, start) := ofEnd prefix_ range.start
  let (more, stop) := (range.stop?.map (ofEnd (prefix_ ++ "end"))).getD (#[], {})
  (fields ++ more, { start, stop, unspecified? := range.unspecified? })

/-- Turns both ends of a range into dates of the Julian calendar where that was still used. -/
def Range.toJulian (range : Range) (gregorianStart : Point) : Range :=
  let convert : End → End
    | .point point => .point (point.toJulian gregorianStart)
    | other => other
  { range with start := convert range.start, stop? := range.stop?.map convert }

end Biber.Dates

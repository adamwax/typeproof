import Index.Transcript

/-!
# Page numbers

A page number can have several parts, as in `II-12`, and each part is a number of some kind.
-/

namespace Index

open scoped Bib

/-- The kinds of numbers. Without a style, they come in this order. -/
inductive NumeralKind where
  | lowerRoman | upperRoman | arabic | lowerLetter | upperLetter
deriving BEq

namespace NumeralKind

/-- What a style calls a kind in its `page_precedence`. -/
def code : NumeralKind → Char
  | .lowerRoman => 'r'
  | .upperRoman => 'R'
  | .arabic => 'n'
  | .lowerLetter => 'a'
  | .upperLetter => 'A'

def all : List NumeralKind := [.lowerRoman, .upperRoman, .arabic, .lowerLetter, .upperLetter]

end NumeralKind

/-! ## The order of the kinds -/

/-- What a style says about the kinds. -/
structure Precedence where
  /-- The kinds that pages can have, by their codes. -/
  specification : ByteArray := "rnaRA"
  /-- All kinds in their order, which counts before the values. In makeindex, Arabic numbers from 26 on come among the small
  letters. -/
  order : List NumeralKind := NumeralKind.all

/-- The order that a style asks for, or what is wrong with it. The kinds that it leaves out come last. -/
def Precedence.of (specification : ByteArray) : Except String Precedence := do
  let mut order := []
  for c in specification do
    if order.length == NumeralKind.all.length then throw "Page precedence specification string too long."
    let some kind := NumeralKind.all.find? (·.code.toUInt8 == c)
      | throw s!"Unknow type `{Char.ofUInt8 c}' in page precedence specification."
    if order.contains kind then
      let specification := String.ofList (specification.toList.map Char.ofUInt8)
      -- makeindex does not tell the two kinds of letters apart here.
      let code := if kind == .lowerLetter then 'A' else kind.code
      throw s!"Multiple instances of type `{code}' in page precedence specification `{specification}'."
    order := order ++ [kind]
  return { specification, order := order ++ NumeralKind.all.filter (!order.contains ·) }

def Precedence.contains (precedence : Precedence) (kind : NumeralKind) : Bool :=
  precedence.specification.toList.contains kind.code.toUInt8

/-! ## Pages -/

/-- One part of a page number. -/
structure Numeral where
  kind : NumeralKind
  /-- How many kinds come before this one. -/
  rank : Nat
  value : Int32
deriving BEq

structure Page where
  text : ByteArray := .empty
  numerals : Array Numeral := #[]
deriving Inhabited

namespace Page

/-- The order of pages. If the values of two numbers are too far apart for 32 bits, it is the wrong way round. -/
protected def compare (a b : Page) : Ordering :=
  let orders := (a.numerals.zip b.numerals).map fun (a, b) => (compare a.rank b.rank).then (compare (a.value - b.value) 0)
  (orders.find? (· != .eq)).getD (compare a.numerals.size b.numerals.size)

/-- The kind of the first part. Pages with different ones are never in a range together. -/
def firstKind? (page : Page) : Option NumeralKind := page.numerals[0]?.map (·.kind)

/-- Whether two pages differ in their last parts only. -/
def isInSectionOf (a b : Page) : Bool :=
  a.numerals.size == b.numerals.size && a.numerals.pop == b.numerals.pop

/-- How many pages `b` comes after `a`, if the two are in the same section and have numbers of the same kind there. -/
def distance? (a b : Page) : Option Int32 := do
  let (first, last) := (← a.numerals.back?, ← b.numerals.back?)
  guard (a.isInSectionOf b && first.kind == last.kind)
  return last.value - first.value

end Page

/-! ## Reading -/

/-- The most parts that a page number can have. -/
def maxNumerals : Nat := 10

/-- What kind of number each part had when a page last had so many parts. A letter such as `c` can be a Roman number, and
this decides about it. -/
abbrev Memory := Array (Option NumeralKind)

private abbrev PageM := ExceptT Message (StateM Memory)

private def remember (part : Nat) (kind : Option NumeralKind) : PageM Unit :=
  modify fun memory => (memory ++ Array.replicate (part + 1 - memory.size) none).set! part kind

/-- The value of a Roman digit. -/
private def romanDigit? (kind : NumeralKind) (c : UInt8) : Option Int32 :=
  if (if kind == .upperRoman then Bib.toLower c else Bib.toUpper c) == c then none else
  match Char.ofUInt8 (Bib.toLower c) with
  | 'i' => some 1
  | 'v' => some 5
  | 'x' => some 10
  | 'l' => some 50
  | 'c' => some 100
  | 'd' => some 500
  | 'm' => some 1000
  | _ => none

/-- The value of some Roman digits. One before a larger one counts against it, but two in a row do not. -/
private def romanValue (digits : List Int32) : Int32 := go 0 0 digits where
  go (total previous : Int32) : List Int32 → Int32
    | [] => total
    | digit :: rest =>
      if previous == 0 || previous >= digit then go (total + digit) digit rest
      else go (total + digit - 2 * previous) 0 rest

private def arabicValue (digits : List Int32) : Int32 :=
  digits.foldl (fun value digit => value * 10 + digit) 0

private def arabicDigit? (c : UInt8) : Option Int32 :=
  if Bib.isNumeric c then some (c - '0').toInt8.toInt32 else none

/-- Whether `text` has `other` at a position. -/
private def hasAt (text other : ByteArray) (position : Nat) : Bool :=
  text.extract position (position + other.size) == other

/-- Whether a part that starts with a Roman digit is a Roman number, and not a letter. -/
private def isRoman (precedence : Precedence) (roman letter : NumeralKind) (rest : ByteArray) (part : Nat) : PageM Bool := do
  unless precedence.contains roman && (rest[0]?.bind (romanDigit? roman)).isSome do return false
  if (rest[1]?.bind (romanDigit? roman)).isSome || !precedence.contains letter then return true
  let before := (← get).getD part none
  if before == some roman then return true
  if before == some letter then return false
  return (rest[0]?.bind (romanDigit? roman)).any (· <= 10)

/-- Reads the digits of a number up to the compositor, and returns their values and how many they are. -/
private partial def readDigits (compositor rest : ByteArray) (digit? : UInt8 → Option Int32) (what : String)
    (digits : List Int32 := []) : PageM (List Int32) := do
  let some c := rest[digits.length]? | return digits.reverse
  if hasAt rest compositor digits.length then return digits.reverse
  let some digit := digit? c | refuse [s!"{what}: position {digits.length + 1} in ", rest, ".\n"]
  readDigits compositor rest digit? what (digit :: digits)

/-- Reads one part of a page number from the start of `rest`. Returns how long it is, too. -/
private def readNumeral (compositor : ByteArray) (precedence : Precedence) (rest : ByteArray) (part : Nat) :
    PageM (Numeral × Nat) := do
  let c := rest[0]?.getD 0
  let number (kind : NumeralKind) (digit? : UInt8 → Option Int32) (value : List Int32 → Int32) (what : String) := do
    remember part (some kind)
    let digits ← readDigits compositor rest digit? what
    return ({ kind, rank := precedence.order.idxOf kind, value := value digits }, digits.length)
  let letter (kind : NumeralKind) (first : Char) := do
    remember part (some kind)
    return ({ kind, rank := precedence.order.idxOf kind, value := (c - first).toUInt32.toInt32 }, 1)
  if Bib.isNumeric c then return ← number .arabic arabicDigit? arabicValue "Illegal Arabic digit"
  for (roman, kind) in [(NumeralKind.lowerRoman, NumeralKind.lowerLetter), (.upperRoman, .upperLetter)] do
    if ← isRoman precedence roman kind rest part then
      return ← number roman (romanDigit? roman) romanValue "Illegal Roman number"
  if c >= 'a' && c <= 'z' && precedence.contains .lowerLetter then return ← letter .lowerLetter 'a'
  if c >= 'A' && c <= 'Z' && precedence.contains .upperLetter then return ← letter .upperLetter 'A'
  remember part none
  refuse ["Illegal page number ", rest, " or page_precedence ", precedence.specification, ".\n"]

/-- Reads the parts of a page number. What follows a letter does not count. -/
private partial def readNumerals (compositor : ByteArray) (precedence : Precedence) (rest : ByteArray)
    (numerals : Array Numeral := #[]) : PageM (Array Numeral) := do
  let (numeral, size) ← readNumeral compositor precedence rest numerals.size
  if numerals.size == maxNumerals then
    refuse ["Page number ", rest, s!" has too many fields (max. {maxNumerals})."]
  let numerals := numerals.push numeral
  if size < rest.size && hasAt rest compositor size then
    readNumerals compositor precedence (rest.extract (size + compositor.size) rest.size) numerals
  else return numerals

/-- Reads a page number, or says what is wrong with it. -/
def Page.read (compositor : ByteArray) (precedence : Precedence) (text : ByteArray) (memory : Memory) :
    Except Message Page × Memory :=
  let (numerals, memory) := (readNumerals compositor precedence text).run.run memory
  (numerals.map ({ text, numerals := · }), memory)

end Index

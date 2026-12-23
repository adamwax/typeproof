import Pdf.Embed
import Pdf.Syntax
import Tex.Engine.DviFile
import Tex.PdfTeX.Shipping

/-!
# Reading `\special`s

Most of them have the syntax of PDF, in which names like `@this` can stand for objects. Around these are keywords, and lengths
with TeX's units.
-/

namespace Tex.Dvipdfmx

open Engine (TexM)
open Pdf (Decimal Dict Matrix Object Rectangle)
open Pdf.Syntax (byteAt isDigit isRegular isSpace latin1 skipSpace skipWhile startsWith)

/-- A `\special` on a page. -/
structure Special where
  text : ByteArray
  /-- Where it is on the paper, measured from the top left corner. -/
  x : Tex.Scaled
  y : Tex.Scaled

/-- What carries out a `\special`. The state is how far its text has been read, and an exception says what is wrong with it. -/
abbrev SpecialM := ReaderT Special (StateT Nat (ExceptT String TexM))

/-- What `\special`s have done so far. -/
def specials : TexM State := do (← Engine.env).specials.get

def changeSpecials (change : State → State) : TexM Unit := do (← Engine.env).specials.modify change

/-- Tells the author about something that is wrong, in the words of `xdvipdfmx`. -/
def warn (message : String) : TexM Unit := do
  Engine.printNl s!"xdvipdfmx:warning: {message}"
  Engine.printLn
  if (← Engine.history.get) == Engine.spotless then Engine.history.set Engine.warningIssued

/-- Tells the author about something once. -/
def warnOnce (message : String) : TexM Unit := do
  if (← specials).complaints.contains message then return
  changeSpecials fun state => { state with complaints := state.complaints.insert message }
  warn message

/-! ## Words and numbers -/

def skipBlanks : SpecialM Unit := do
  let { text, .. } ← read
  modify (skipWhile isSpace text)

/-- The byte that comes next after blanks, or 0 at the end. -/
def nextByte : SpecialM UInt8 := do
  skipBlanks
  return byteAt (← read).text (← get)

/-- What has not been read. -/
def rest : SpecialM ByteArray := do
  let { text, .. } ← read
  return text.extract (← get) text.size

private def isLetter (byte : UInt8) : Bool :=
  'a'.toUInt8 ≤ byte && byte ≤ 'z'.toUInt8 || 'A'.toUInt8 ≤ byte && byte ≤ 'Z'.toUInt8 || byte == '_'.toUInt8

/-- Reads a word, which is empty if something else comes next. -/
def readWord : SpecialM String := do
  if !isLetter (← nextByte) then return ""
  let { text, .. } ← read
  let start ← get
  let stop := skipWhile (fun byte => isLetter byte || isDigit byte) text start
  set stop
  return latin1 (text.extract start stop)

/-- Reads the next word if it is one of these. -/
def readKeyword? (keywords : List String) : SpecialM (Option String) := do
  let start ← get
  let word ← readWord
  if keywords.contains word then return some word
  set start
  return none

def readKeyword (keyword : String) : SpecialM Bool := return (← readKeyword? [keyword]).isSome

def toDecimal? : Object → Option Decimal
  | .int value => some ⟨value, 0⟩
  | .real value => some value
  | _ => none

def readNumber? : SpecialM (Option Decimal) := do
  skipBlanks
  let some (number, next) := Pdf.Syntax.number? (← read).text (← get) | return none
  set next
  return toDecimal? number

def readNumber : SpecialM Decimal := do
  let some value ← readNumber? | throw "Expecting a number."
  return value

def readFloat : SpecialM Float := return (← readNumber).toFloat

/-- Reads a name such as `@this`, without its `@`. -/
def readName? : SpecialM (Option String) := do
  if (← nextByte) != '@'.toUInt8 then return none
  let { text, .. } ← read
  let start := (← get) + 1
  let stop := skipWhile isRegular text start
  set stop
  return some (latin1 (text.extract start stop))

def readName : SpecialM String := do
  let some name ← readName? | throw "Expecting a name."
  return name

/-! ## Lengths -/

/-- The units of lengths, in PDF points. -/
private def units : List (String × Float) :=
  let point : Float := 72 / 72.27
  let didot : Float := point * 1238 / 1157
  [("pt", point), ("in", 72), ("cm", 72 / 2.54), ("mm", 72 / 25.4), ("bp", 1), ("pc", 12 * point), ("dd", didot),
    ("cc", 12 * didot), ("sp", point / 65536)]

/-- Reads a length, in PDF points. The magnification of the document counts for those without `true`. -/
def readLength : SpecialM Float := do
  let value ← readFloat
  let unit ← readWord
  let isTrue := unit.startsWith "true"
  let unit := if isTrue then (unit.drop 4).toString else unit
  let unit ← if unit.isEmpty then readWord else pure unit
  let some size := if unit.isEmpty then some 1 else units.lookup unit | throw s!"Unknown unit of measure: {unit}"
  let mag ← Engine.magSet.get
  return value * size * (if isTrue || mag == 0 then 1 else mag.toInt.toNat.toFloat / 1000)

/-- TeX's scaled points in a PDF point. -/
def scaledPerPoint : Float := 65536 * 72.27 / 72

/-- A length on the page, given in PDF points. Pages are magnified later. -/
def toScaled (points : Float) : TexM Tex.Scaled := do
  let mag ← Engine.magSet.get
  let scale := if mag == 0 then 1 else mag.toInt.toNat.toFloat / 1000
  return (points * scaledPerPoint / scale).round.toInt64.toInt

/-- A length on the page in PDF points. -/
def toPoints (length : Tex.Scaled) : TexM Float := do
  let mag ← Engine.magSet.get
  return Float.ofInt (Engine.magnify (if mag == 0 then 1000 else mag) length) / scaledPerPoint

/-! ## Sizes and transformations -/

/-- How something is measured, turned and cut. Lengths are in PDF points. -/
structure Placement where
  width? : Option Float := none
  height? : Option Float := none
  depth? : Option Float := none
  across : Float := 1
  up : Float := 1
  /-- What is done to it after that. -/
  matrix : Matrix := {}
  /-- The part of it that counts, and whether the rest of it doesn't show. -/
  box? : Option Rectangle := none
  isCut : Bool := true
  page : Int := 1
  pageBox : PdfTex.PageBox := .crop
  isHidden : Bool := false

/-- What turns something to the left. -/
def rotation (degrees : Float) : Matrix :=
  let angle := degrees * 3.141592653589793 / 180
  { a := angle.cos, b := angle.sin, c := -angle.sin, d := angle.cos }

/-- Reads dimensions and transformations in any order. -/
partial def readPlacement (placement : Placement := {}) : SpecialM Placement := do
  let start ← get
  let key ← readWord
  match key with
  | "" => return placement
  | "width" => readPlacement { placement with width? := some (← readLength) }
  | "height" => readPlacement { placement with height? := some (← readLength) }
  | "depth" => readPlacement { placement with depth? := some (← readLength) }
  | "xscale" => readPlacement { placement with across := ← readFloat }
  | "yscale" => readPlacement { placement with up := ← readFloat }
  | "scale" =>
    let scale ← readFloat
    readPlacement { placement with matrix := placement.matrix * Matrix.scale scale scale }
  | "rotate" => readPlacement { placement with matrix := placement.matrix * rotation (← readFloat) }
  | "matrix" =>
    let values ← (Array.range 6).mapM fun _ => readFloat
    readPlacement { placement with matrix := placement.matrix * (Matrix.ofFloats? values).getD {} }
  | "bbox" =>
    let values ← (Array.range 4).mapM fun _ => readFloat
    readPlacement { placement with box? := Rectangle.ofFloats? values }
  | "clip" => readPlacement { placement with isCut := (← readFloat) != 0 }
  | "page" => readPlacement { placement with page := (← readFloat).toInt64.toInt }
  | "pagebox" =>
    let box ← match ← readWord with
      | "mediabox" => pure .media
      | "cropbox" => pure .crop
      | "bleedbox" => pure .bleed
      | "trimbox" => pure .trim
      | "artbox" => pure .art
      | word => throw s!"Unknown page box: {word}"
    readPlacement { placement with pageBox := box }
  | "hide" => readPlacement { placement with isHidden := true }
  | _ =>
    set start
    throw s!"Unrecognized key or invalid value for dimension/transformation: {key}"

/-! ## Objects -/

/-- The page that is being shipped out, counted from 1. -/
def pageNumber : TexM Nat := return (← (← Engine.env).pages.get).size

/-- The object that has a name, or will have it. -/
def objectNumber (name : String) : TexM Nat := do
  if let some { number, .. } := (← specials).objects[name]? then return number
  let number ← Engine.newObject
  changeSpecials fun state => { state with objects := state.objects.insert name { number } }
  return number

/-- Where the `\special` is on the page, measured from the lower left corner in PDF points. -/
def place : SpecialM (Float × Float) := do
  let { x, y, .. } ← read
  let (x, y) := (← specials).graphics.transform?.elim (x, y) (·.move x y)
  let height := ((← (← Engine.env).pages.get).back?.map (·.height)).getD 0
  return (← toPoints x, Float.ofInt height / scaledPerPoint - (← toPoints y))

def real (value : Float) (places : Nat := 3) : Object := .real (Decimal.ofFloat value places)

/-- What a name stands for inside an object. -/
private def namedObject (name : String) : SpecialM Object := do
  let page (number : Nat) : SpecialM Object := return .ref (← Engine.pageObject number) 0
  match name with
  | "xpos" => return real (← place).1
  | "ypos" => return real (← place).2
  | "thispage" => page (← pageNumber)
  | "nextpage" => page ((← pageNumber) + 1)
  | "prevpage" => page (max 1 ((← pageNumber) - 1))
  | _ =>
    if name.startsWith "page" then
      if let some number := (name.drop 4).toNat? then return ← page number
    if ["catalog", "docinfo", "names", "pages", "resources"].contains name then
      warnOnce s!"@{name} can only be added to, not referred to."
      return .null
    return .ref (← objectNumber name) 0

mutual

/-- Reads an object. -/
partial def readObject : SpecialM Object := do
  let { text, .. } ← read
  modify (skipSpace text)
  if let some name ← readName? then return ← namedObject name
  let start ← get
  if byteAt text start == '['.toUInt8 then
    set (start + 1)
    return .array (← readItems #[])
  if startsWith text start "<<" then
    set (start + 2)
    return .dict ⟨← readEntries #[]⟩
  match Pdf.Syntax.object text start with
  | .ok (object, next) => do
    set next
    return object
  | .error _ => throw "Expecting an object."

/-- Reads the rest of an array. -/
partial def readItems (items : Array Object) : SpecialM (Array Object) := do
  let { text, .. } ← read
  modify (skipSpace text)
  if byteAt text (← get) == ']'.toUInt8 then
    modify (· + 1)
    return items
  readItems (items.push (← readObject))

/-- Reads the rest of a dictionary. -/
partial def readEntries (entries : Array (String × Object)) : SpecialM (Array (String × Object)) := do
  let { text, .. } ← read
  modify (skipSpace text)
  let start ← get
  if startsWith text start ">>" then
    set (start + 2)
    return entries
  if byteAt text start != '/'.toUInt8 then throw "Expecting a key in a dictionary."
  let (key, next) := Pdf.Syntax.name text (start + 1)
  set next
  readEntries (entries.push (key, ← readObject))

end

/-- Reads an object if there is one. -/
def readObject? : SpecialM (Option Object) := do if (← nextByte) == 0 then return none else some <$> readObject

def readDict : SpecialM Dict := do
  let .dict entries ← readObject | throw "Expecting a dictionary."
  return entries

/-- Reads a dictionary if there is one, which is empty otherwise. -/
def readDict? : SpecialM Dict := do if (← nextByte) == '<'.toUInt8 then readDict else return {}

def readString : SpecialM ByteArray := do
  let .string bytes ← readObject | throw "Expecting a string."
  return bytes

/-! ## Texts that people read -/

/-- The entries whose strings are for people. -/
private def textKeys : List String :=
  ["Title", "Author", "Subject", "Keywords", "Creator", "Producer", "Contents", "Subj", "TU", "T", "TM"]

/-- Turns UTF-8 into UTF-16, which PDF has for such strings. ASCII and what is UTF-16 already stay the same. -/
def toPdfText (bytes : ByteArray) : ByteArray :=
  if bytes.data.all (· < 0x80) || byteAt bytes 0 == 0xfe && byteAt bytes 1 == 0xff then bytes
  else match String.fromUTF8? bytes with
    | none => bytes
    | some text => (Pdf.Syntax.hexString (s!"FEFF{Pdf.Serialize.utf16 text}>").toUTF8 0).1

/-- Changes the strings in an object that people read. -/
partial def withPdfTexts (object : Object) : Object :=
  match object with
  | .dict entries => .dict (dictWithPdfTexts entries)
  | .array items => .array (items.map withPdfTexts)
  | object => object
where
  dictWithPdfTexts (dict : Dict) : Dict := ⟨dict.entries.map fun (key, value) =>
    match value with
    | .string bytes => (key, if textKeys.contains key then .string (toPdfText bytes) else value)
    | value => (key, withPdfTexts value)⟩

/-- Reads a dictionary with texts for people. -/
def readTextDict : SpecialM Dict := return (withPdfTexts (.dict (← readDict))).toDict

end Tex.Dvipdfmx

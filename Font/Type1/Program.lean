import Font.Encoding
import Font.Type1.Cipher

/-! Type 1 font programs, read from PFB files, PFA files, or the streams of a PDF. -/

namespace Font

open PostScript
open Pdf (Decimal Encoding)

/-- A piece of a font program: text to keep as it is, or the place of something that may change. -/
inductive Type1.Piece where
  | text (bytes : ByteArray)
  | name
  | matrix
  | italicAngle
  | encoding
  /-- The subroutines, with the names of the procedures that read one and that store it. -/
  | subrs (read store : String)
  /-- The glyphs, likewise. -/
  | glyphs (read store : String)
deriving Inhabited

structure Type1 where
  name : String := ""
  /-- What people call it together with its other styles. -/
  family : String := ""
  /-- Maps the units that outlines are in to units of the font size. -/
  matrix : Vector Decimal 6 := #v[0.001, 0, 0, 0.001, 0, 0]
  /-- The left, lower, right, and upper edge of all glyphs laid over each other, before `matrix`. -/
  boundingBox : Vector Decimal 4 := #v[0, 0, 0, 0]
  /-- In degrees from the vertical, negative for fonts that lean to the right. -/
  italicAngle : Decimal := 0
  isFixedPitch : Bool := false
  /-- The usual width of vertical stems. -/
  stemWidth : Option Decimal := none
  encoding : Encoding := .replicate 256 ""
  subrs : Array ByteArray := #[]
  /-- The name and the charstring of every glyph. -/
  glyphs : Array (String × ByteArray) := #[]
  /-- How many bytes of padding begin each encrypted charstring, if they are encrypted at all. -/
  padding : Option Nat := some 4
  /-- The program up to `eexec`. -/
  clearText : Array Type1.Piece := #[]
  /-- The program after `eexec`, decrypted. -/
  privateText : Array Type1.Piece := #[]
deriving Inhabited

namespace Type1

private structure State where
  position : Nat := 0
  /-- Where the text begins that `pieces` lacks. -/
  pending : Nat := 0
  pieces : Array Piece := #[]
  font : Type1 := {}

private abbrev Reader := ReaderT ByteArray (StateT State (Except String))

private def setPosition (position : Nat) : Reader Unit :=
  modify fun s => { s with position }

private def update (change : Type1 → Type1) : Reader Unit :=
  modify fun s => { s with font := change s.font }

private def peek : Reader (Option Lexeme) :=
  return token? (← read) (← get).position

private def next : Reader Lexeme := do
  let some lexeme ← peek | throw "the font program ends early"
  setPosition lexeme.stop
  return lexeme

private def nextNatural : Reader Nat := do
  match (← next).token with
  | .number { mantissa := .ofNat value, places := 0 } => return value
  | _ => throw s!"the font program lacks a number near byte {(← get).position}"

private def nextWord : Reader String := do
  match (← next).token with
  | .word name => return name
  | _ => throw s!"the font program lacks a procedure near byte {(← get).position}"

/-- Ends the text so far at `start`, and leaves out what follows up to `stop`. -/
private def leaveOut (start stop : Nat) : Reader Unit := do
  let text := (← read).extract (← get).pending start
  modify fun s => { s with pending := stop, pieces := s.pieces.push (.text text) }

private def replace (start stop : Nat) (piece : Piece) : Reader Unit := do
  leaveOut start stop
  modify fun s => { s with pieces := s.pieces.push piece }

/-- Ends the text so far at the current position, and the line with it. -/
private def finishText : Reader Unit := do
  let text := (← read).extract (← get).pending (← get).position
  modify fun s => { s with pieces := s.pieces.push (.text (text.push '\n'.toUInt8)) }

/-- Skips the rest of a procedure whose opening brace has been read. -/
private def skipProcedure : Reader Unit := do
  let mut depth := 1
  while depth > 0 do
    match (← next).token with
    | .word "{" => depth := depth + 1
    | .word "}" => depth := depth - 1
    | _ => pure ()

/-- Reads numbers in brackets or braces, and says where they start. -/
private def readNumbers : Reader (Array Decimal × Nat) := do
  let { start, .. } ← next
  let mut numbers := #[]
  repeat
    match (← next).token with
    | .number value => numbers := numbers.push value
    | _ => break
  return (numbers, start)

/-- Words that restrict access to a value before the word that stores it. -/
private def isRestriction (word : String) : Bool :=
  word == "readonly" || word == "noaccess" || word == "executeonly"

/-- Reads what stores a value, such as `NP` or `noaccess put`. -/
private def readStore : Reader String := do
  let first ← nextWord
  if isRestriction first then return s!"{first} {← nextWord}" else return first

/-- Leaves out the definition of a key that starts at `start`, along with the end of its line. -/
private def leaveOutDefinition (start : Nat) : Reader Unit := do
  repeat
    if let .word word := (← next).token then
      unless isRestriction word || word == "[" || word == "]" do break
  let { position, .. } ← get
  let isLineEnd := [10, 13].contains (Pdf.Syntax.byteAt (← read) position)
  leaveOut start (if isLineEnd then position + 1 else position)

/-- What operators work on that fill an encoding. -/
private inductive Operand where
  | encoding
  | number (value : Nat)
  | name (name : String)
  | names (names : Array String)

/-- Runs an operator that fills an encoding. The last operand is the first in the list. The Cyrillic fonts of BaKoMa copy
parts of an encoding to other places in it. -/
private def fill (encoding : Encoding) : String → List Operand → Encoding × List Operand
  | "dup", operand :: rest => (encoding, operand :: operand :: rest)
  | "exch", last :: operand :: rest => (encoding, operand :: last :: rest)
  | "get", .number code :: .encoding :: rest => (encoding, .name (encoding.getD code "") :: rest)
  | "put", .name name :: .number code :: .encoding :: rest => (encoding.setIfInBounds code name, rest)
  | "getinterval", .number count :: .number start :: .encoding :: rest =>
    (encoding, .names (encoding.extract start (start + count)) :: rest)
  | "putinterval", .names names :: .number start :: .encoding :: rest =>
    (names.size.fold (init := encoding) fun i _ encoding => encoding.setIfInBounds (start + i) names[i], rest)
  -- A loop only gives all codes the name `.notdef`.
  | _, _ => (encoding, [.encoding])

/-- Reads the value of `Encoding`, either a standard one or an array made in place. -/
private def readEncoding : Reader Unit := do
  let first ← next
  let mut encoding : Encoding := .replicate 256 ""
  let mut stop := first.stop
  match first.token with
  | .word "StandardEncoding" => encoding := .standard
  | .word "[" =>
    let (names, position) ← readGlyphNames (← read) (← get).position
    setPosition position
    encoding := names
    stop := position
  | .number _ =>
    let mut operands : List Operand := [.encoding]
    repeat
      let lexeme ← next
      match lexeme.token with
      | .word "def" => setPosition lexeme.start; break
      | .word "{" => skipProcedure
      | .word operator => (encoding, operands) := fill encoding operator operands
      | .number value => operands := .number value.mantissa.toNat :: operands
      | .literal name => operands := .name (if name == ".notdef" then "" else name) :: operands
      | .string => pure ()
      stop := (← get).position
  | _ => pure ()
  replace first.start stop .encoding
  update ({ · with encoding })

private def readClearEntry (key : String) (start : Nat) : Reader Unit := do
  match key with
  | "FontName" =>
    if let some { token := .literal name, start, stop } ← peek then
      replace start stop .name
      update ({ · with name })
  | "FamilyName" =>
    if let some { token := .string, start, stop } ← peek then
      let family := Pdf.Syntax.latin1 ((← read).extract (start + 1) (stop - 1))
      update ({ · with family })
  | "FontMatrix" =>
    let (numbers, start) ← readNumbers
    if h : numbers.size = 6 then
      replace start (← get).position .matrix
      update ({ · with matrix := ⟨numbers, h⟩ })
  | "FontBBox" =>
    let (numbers, _) ← readNumbers
    if h : numbers.size = 4 then
      update ({ · with boundingBox := ⟨numbers, h⟩ })
  | "ItalicAngle" =>
    if let some { token := .number italicAngle, start, stop } ← peek then
      replace start stop .italicAngle
      update ({ · with italicAngle })
  | "isFixedPitch" =>
    let isFixedPitch := (← peek).any (·.token == .word "true")
    update ({ · with isFixedPitch })
  | "Encoding" => readEncoding
  | "UniqueID" | "XUID" => leaveOutDefinition start
  | _ => pure ()

/-- Leaves out the question some fonts begin with, whether the printer has the font already. It would be
the wrong question about a subset. -/
private def leaveOutGuard : Reader Unit := do
  let some { token := .word "FontDirectory", start, .. } ← peek | return
  let mut stop := start
  repeat
    let lexeme ← next
    match lexeme.token with
    | .number _ => stop := lexeme.start
    | .word "{" => skipProcedure
    | .word "dict" => break
    | _ => pure ()
  leaveOut start stop

private def readClearText : Reader Unit := do
  leaveOutGuard
  repeat
    let some { token, start, stop } ← peek | throw "there is no Type 1 font in the file"
    setPosition stop
    match token with
    | .word "eexec" => break
    | .word "{" => skipProcedure
    | .literal key => readClearEntry key start
    | _ => pure ()
  finishText

/-- Reads the length of a charstring, the name of the procedure that reads it, and the charstring. -/
private def readCharstring : Reader (ByteArray × String) := do
  let length ← nextNatural
  let read ← nextWord
  let data ← readThe ByteArray
  let start := (← get).position + 1
  if data.size < start + length then throw "a charstring runs past the end of the font program"
  setPosition (start + length)
  let charstring := data.extract start (start + length)
  match (← get).font.padding with
  | none => return (charstring, read)
  | some padding =>
    return ((Cipher.decrypt Cipher.charstringKey charstring).extract padding length, read)

private def readSubrs : Reader Unit := do
  let { start, .. } ← next
  discard next
  let mut subrs := #[]
  let mut names := none
  repeat
    let some { token := .word "dup", .. } ← peek | break
    discard next
    let index ← nextNatural
    let (charstring, read) ← readCharstring
    names := some (read, ← readStore)
    if index < 65536 then
      subrs := (subrs ++ .replicate (index + 1 - subrs.size) .empty).set! index charstring
  if let some (read, store) := names then
    replace start (← get).position (.subrs read store)
  update ({ · with subrs })

private def readGlyphs : Reader Unit := do
  let { start, .. } ← next
  let mut glyphs := #[]
  let mut names := none
  let mut stop := start
  repeat
    match (← next).token with
    | .literal name =>
      let (charstring, read) ← readCharstring
      names := some (read, ← readStore)
      glyphs := glyphs.push (name, charstring)
      stop := (← get).position
    | .word "end" => break
    | _ => pure ()
  let some (read, store) := names | throw "the font has no glyphs"
  replace start stop (.glyphs read store)
  setPosition stop
  update ({ · with glyphs })

private def readPrivateText : Reader Unit := do
  repeat
    let { token, start, .. } ← next
    match token with
    | .word "{" => skipProcedure
    | .literal "lenIV" =>
      if let some { token := .number { mantissa, places := 0 }, .. } ← peek then
        update ({ · with padding := mantissa.toNat? })
    | .literal "StdVW" =>
      let (numbers, _) ← readNumbers
      update ({ · with stemWidth := numbers[0]? })
    | .literal "UniqueID" => leaveOutDefinition start
    | .literal "Subrs" => readSubrs
    | .literal "CharStrings" => readGlyphs; break
    | _ => pure ()
  repeat
    let some { token, stop, .. } ← peek | break
    setPosition stop
    if token == .word "closefile" then break
  finishText

/-- Joins the segments of a PFB file. Any other file is one piece already. -/
private def joinSegments (file : ByteArray) : Except String ByteArray := do
  let byte := Pdf.Syntax.byteAt file
  let mut position := 0
  let mut joined := .empty
  if byte 0 != 128 then return file
  while byte position == 128 && byte (position + 1) != 3 do
    let start := position + 6
    let length := (List.range 4).foldr (init := 0) fun i length => 256 * length + (byte (position + 2 + i)).toNat
    if file.size < start + length then throw "the font file is cut short"
    joined := joined ++ file.extract start (start + length)
    position := start + length
  return joined

/-- Reads pairs of hexadecimal digits up to anything that is neither a digit nor a space. -/
private def decodeHexadecimal (text : ByteArray) : ByteArray := Id.run do
  let mut out := .empty
  let mut high := none
  for byte in text do
    match Pdf.Syntax.hexValue? byte, high with
    | some digit, none => high := some digit
    | some digit, some digits => out := out.push (digits * 16 + digit); high := none
    | none, _ => unless Pdf.Syntax.isSpace byte do break
  return out

def parse (file : ByteArray) : Except String Type1 := do
  let program ← joinSegments file
  let ((), clear) ← (readClearText.run program).run {}
  let isBlank (byte : UInt8) := byte == 32 || byte == 9 || byte == 10 || byte == 13
  let start := Pdf.Syntax.skipWhile isBlank program clear.position
  let cipher := program.extract start program.size
  let isHexadecimal := (cipher.extract 0 4).data.all fun byte => (Pdf.Syntax.hexValue? byte).isSome
  let cipher := if isHexadecimal then decodeHexadecimal cipher else cipher
  let privateText := (Cipher.decrypt Cipher.privateKey cipher).extract 4 cipher.size
  let ((), hidden) ← (readPrivateText.run privateText).run { font := clear.font }
  return { hidden.font with clearText := clear.pieces, privateText := hidden.pieces }

/-- The charstring of the glyph called `name`. -/
def charstring? (font : Type1) (name : String) : Option ByteArray :=
  font.glyphs.findSome? fun (glyph, charstring) => if glyph == name then some charstring else none

end Type1

end Font

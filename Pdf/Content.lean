import Std.Data.HashMap
import Pdf.Serialize
import Pdf.WordText
import Tex.Page

/-! Turning what TeX puts on a page into PDF drawing operators. Positions are written in thousandths
of PDF's point, which is 1/72 inch where TeX's is 1/72.27. -/

namespace Pdf.Content

/-- Rounds to the nearest thousandth of a PDF point. -/
def thousandths (length : Tex.Scaled) : Int :=
  (length * 6250 + 205568) / 411136

/-- What the operators for a font's glyphs depend on. -/
structure Face where
  /-- The font's name among the resources of every page that uses it. -/
  name : String
  /-- The font's size in PDF points. -/
  size : Decimal
  /-- How much wider than usual its glyphs are, in thousandths. -/
  expansion : Int
  /-- How far each code moves the pen, in thousandths of the size. -/
  widths : FloatArray
deriving Inhabited

/-- The first four numbers of a text matrix that leaves glyphs as they are, in ten-thousandths. -/
def upright : Array Int := #[10000, 0, 0, 10000]

/-- What the operators for words depend on. Fonts that only differ in their size and look have the same outlines, and so the same name
and object. -/
structure WordFace where
  /-- The font's name among the resources of every page that uses it. -/
  name : String
  /-- The object of the font. -/
  object : Nat
  /-- How far each glyph moves the pen, in thousandths of the font's size. -/
  widths : Std.HashMap Nat Float
  /-- The text that each glyph stands for. -/
  texts : Std.HashMap Nat String
  /-- The font's size in PDF points. -/
  size : Decimal := ⟨10, 0⟩
  /-- The first four numbers of the text matrix, which stretch, slant and turn glyphs, in ten-thousandths. -/
  matrix : Array Int := upright
  /-- How much wider than usual the glyphs are. -/
  extend : Float := 1
  /-- Whether a glyph moves the pen from its top to its bottom. The matrix turns that to the right. -/
  isVertical : Bool := false
  /-- Operators for the colour of the glyphs, and for lines along their edges. -/
  look : ByteArray := .empty
  /-- The graphics state that these refer to: its name among the resources, and its object. -/
  state? : Option (String × Nat) := none

/-- What an image has to do with the transparency group that a page is. -/
inductive Group where
  | none
  /-- For a picture that is partly clear. -/
  | picture
  /-- For an included page that is itself a group. -/
  | page (group : Object)

/-- An image or a form that pages draw. -/
structure Drawable where
  name : String
  /-- How large an included page is by itself. Pictures are a PDF point wide and high. -/
  size? : Option (Tex.Scaled × Tex.Scaled) := none
  /-- How far its reference point is above its bottom. -/
  depth : Tex.Scaled := 0
  group : Group := .none
deriving Inhabited

structure Writer where
  faces : Array Face
  /-- There is nothing for fonts whose words cannot be shown. -/
  wordFaces : Array (Option WordFace)
  drawables : Std.HashMap Nat Drawable
  /-- The height of the page, from which PDF measures upwards. -/
  height : Tex.Scaled
  out : ByteArray := .empty
  /-- How far to the right of the page's lower left corner the origin is, and how far above it. -/
  originLeft : Int := 0
  originBottom : Int := 0
  /-- Whether a text object is open. -/
  isText : Bool := false
  /-- Whether a string is open in that text object. -/
  isString : Bool := false
  /-- A font by its place in `faces`, or in `wordFaces` after those. -/
  font : Option Nat := none
  expansion : Int := 0
  /-- What changes the look of the glyphs in that text object. -/
  look : ByteArray := .empty
  matrix : Array Int := upright
  /-- Whether another string of a word can go on where the last one ended. -/
  isLine : Bool := false
  /-- Where the current line starts. -/
  left : Int := 0
  bottom : Int := 0
  /-- How far from there the pen is, in thousandths of the font's size. -/
  pen : Float := 0
deriving Inhabited

namespace Writer

@[inline] def write (words : String) (writer : Writer) : Writer :=
  { writer with out := Serialize.text words writer.out }

@[inline] def number (value : Int) (writer : Writer) (places : Nat := 3) : Writer :=
  { writer with out := (Serialize.decimal { mantissa := value, places } writer.out).push 32 }

def endString (writer : Writer) : Writer :=
  if writer.isString then { writer with isString := false }.write ")]TJ\n" else writer

/-- Ends the text object, with the usual width of glyphs restored for whatever comes after. -/
def endText (writer : Writer) : Writer :=
  if !writer.isText then writer
  else
    let writer := writer.endString
    let writer := if writer.expansion == 0 then writer else writer.write "100 Tz\n"
    let writer := { writer with isText := false, font := none, expansion := 0, isLine := false }.write "ET\n"
    if writer.look.isEmpty then writer else { writer with look := .empty }.write "Q\n"

/-- Ends the text object and moves the origin. -/
def moveOrigin (left bottom : Int) (writer : Writer) : Writer :=
  let writer := writer.endText
  if left == writer.originLeft && bottom == writer.originBottom then writer
  else
    let { originLeft, originBottom, .. } := writer
    { writer with originLeft := left, originBottom := bottom }.write "1 0 0 1 "
      |>.number (left - originLeft) |>.number (bottom - originBottom) |>.write "cm\n"

def beginText (writer : Writer) (look : ByteArray := .empty) : Writer :=
  if writer.isText && writer.look == look then writer
  else
    let writer := { writer.moveOrigin 0 0 with isText := true, font := none, left := 0, bottom := 0, look, matrix := upright }
    let writer := if look.isEmpty then writer else { writer with out := (Serialize.text "q " writer.out ++ look).push 10 }
    writer.write "BT\n"

def setFont (font : Nat) (writer : Writer) : Writer :=
  let face := writer.faces.getD font default
  let isStretched := face.expansion != writer.expansion
  let writer := { writer.endString with font := some font, expansion := face.expansion, isLine := false }
  let writer := writer.write s!"/{face.name} " |>.number face.size.mantissa face.size.places |>.write "Tf\n"
  if isStretched then writer.number (1000 + face.expansion) 1 |>.write "Tz\n" else writer

def pushCode (code : UInt8) (writer : Writer) : Writer :=
  { writer with out := Serialize.stringByte code writer.out }

/-- Starts a string at a new place, which is given relative to where the last line started if glyphs are not to be turned or stretched. -/
def beginString (left bottom : Int) (writer : Writer) (matrix : Array Int := upright) : Writer :=
  let writer := writer.endString
  let writer :=
    if matrix == upright && writer.matrix == upright then
      writer.number (left - writer.left) |>.number (bottom - writer.bottom) |>.write "Td\n[("
    else
      let writer := matrix.foldl (init := writer) fun writer value => writer.number value 4
      writer.number left |>.number bottom |>.write "Tm\n[("
  { writer with left, bottom, matrix, pen := 0, isString := true, isLine := true }

def farthestShift : Float := 30000

def glyph (font : Nat) (code : UInt8) (x y : Tex.Scaled) (writer : Writer) : Writer :=
  let face := writer.faces.getD font default
  let writer := writer.beginText
  let writer := if writer.font == some font then writer else writer.setFont font
  let bottom := thousandths (writer.height - y)
  let stretch := 1 + Float.ofInt face.expansion / 1000
  let target := (Float.ofInt x * 25000 / 1644544 - Float.ofInt writer.left) / (face.size.toFloat * stretch)
  let shift := (writer.pen - target).round
  let writer :=
    if writer.isString && bottom == writer.bottom && shift.abs < farthestShift then
      if shift == 0 then writer
      else
        let writer := { writer with pen := writer.pen - shift }.write ")"
        { writer with out := (Serialize.integer shift.toInt64.toInt writer.out).push '('.toUInt8 }
    else writer.beginString (thousandths x) bottom
  let writer := writer.pushCode code
  { writer with pen := writer.pen + (if h : code.toNat < face.widths.size then face.widths[code.toNat] else 0) }

def setWordFont (font : Nat) (face : WordFace) (writer : Writer) : Writer :=
  let key := writer.faces.size + font
  if writer.font == some key then writer
  else
    let writer := writer.endString
    let writer := if writer.expansion == 0 then writer else writer.write "100 Tz\n"
    { writer with font := some key, expansion := 0, isLine := false }.write s!"/{face.name} "
      |>.number face.size.mantissa face.size.places |>.write "Tf\n"

/-- After a gap wider than this, a word starts a new array of strings, as in TeX Live. Programs take an array for one piece of text. -/
def widestGap : Float := 3000

/-- Writes a glyph of a word. Where the next one starts by itself, no number is needed. -/
def placedGlyph (face : WordFace) (glyph : Nat) (x y : Tex.Scaled) (writer : Writer) : Writer :=
  let bottom := thousandths (writer.height - y)
  let target := (Float.ofInt x * 25000 / 1644544 - Float.ofInt writer.left) / (face.size.toFloat * face.extend)
  let gap := (target - writer.pen).round
  let writer :=
    if writer.isLine && bottom == writer.bottom && gap.abs ≤ widestGap then
      if writer.isString && gap == 0 then writer
      else
        let writer := { writer with pen := writer.pen + gap, isString := true }.write (if writer.isString then ")" else "[")
        /- Such a number moves the pen to the left, but down if text runs down. -/
        let shift := if face.isVertical then gap else -gap
        let writer := if gap == 0 then writer else { writer with out := Serialize.integer shift.toInt64.toInt writer.out }
        writer.write "("
    else writer.beginString (thousandths x) bottom face.matrix
  let writer := writer.pushCode (glyph / 256).toUInt8 |>.pushCode glyph.toUInt8
  { writer with pen := writer.pen + face.widths.getD glyph 0 }

/-- Writes glyphs, and beside them what they stand for if that is given. -/
def placedGlyphs (face : WordFace) (glyphs : Array Font.OpenType.PlacedGlyph) (text? : Option String) (x y : Tex.Scaled) (writer : Writer) : Writer :=
  let writer := text?.elim writer fun text => writer.endString.write s!"/Span <</ActualText <FEFF{Serialize.utf16 text}>>> BDC\n"
  let writer := glyphs.foldl (init := writer) fun writer glyph => writer.placedGlyph face glyph.id.toNat (x + glyph.x) (y + glyph.y)
  if text?.isSome then writer.endString.write "EMC\n" else writer

/-- Whether the glyphs of a word follow each other on a line. Programs see several words where there are gaps between letters or marks
above them. -/
def isInRow (face : WordFace) (word : Font.OpenType.Word) : Bool :=
  let unit := face.size.toFloat * face.extend * 1644544 / 25000
  (word.glyphs.foldl (init := (true, none)) fun ((isInRow, pen?) : Bool × Option Float) { id, x, y, .. } =>
    let start := .ofInt x / unit
    let isNext := y == 0 && pen?.all fun pen => -180 < start - pen && start - pen < 80
    (isInRow && isNext, some (start + face.widths.getD id.toNat 0))).1

/-- Writes a word. Its text stands beside it if its glyphs don't spell it out. Many programs turn the letters of Hebrew and Arabic around
even there, so in such words only those parts have a text that need it. -/
def word (font : Nat) (x y : Tex.Scaled) (word : Font.OpenType.Word) (writer : Writer) : Writer :=
  match writer.wordFaces.getD font none with
  | none => writer
  | some face =>
    let writer := (writer.beginText face.look).setWordFont font face
    let parts := WordText.parts word
    let text := String.ofList (word.text.toList.map fun char => .ofNat char.toNat)
    if text.any Spelling.isFromRight then
      parts.foldl (init := writer) fun writer part =>
        writer.placedGlyphs face part.glyphs (if part.isSpelledBy face.texts then none else part.text?) x y
    else
      let isPlain := text.isEmpty || isInRow face word && parts.all (·.isSpelledBy face.texts)
      writer.placedGlyphs face word.glyphs (if isPlain then none else some text) x y

/-- Writes how far a place is from the origin. -/
def place (x y : Tex.Scaled) (writer : Writer) : Writer :=
  writer.number (thousandths x - writer.originLeft) |>.number (thousandths (writer.height - y) - writer.originBottom)

/-- Draws a rule. One that is at most a point of PDF thick is a line, as pdfTeX has it. Many programs show an area in whole pixels, so
that thin rules would look bolder there than they are, and those of a table all alike. -/
def rule (x y width height : Tex.Scaled) (writer : Writer) : Writer :=
  let point : Tex.Scaled := 65782
  let line (thickness left bottom right top : Tex.Scaled) : Writer :=
    writer.endText.write "q []0 d 0 J " |>.number (thousandths thickness) |>.write "w " |>.place left bottom |>.write "m "
      |>.place right top |>.write "l S Q\n"
  if width ≤ 0 || height ≤ 0 then writer
  else if height ≤ point then line height x (y - height / 2) (x + width) (y - height / 2)
  else if width ≤ point then line width (x + width / 2) y (x + width / 2) (y - height)
  else writer.endText.place x y |>.number (thousandths width) |>.number (thousandths height) |>.write "re f\n"

/-- Writes operators for which the origin is at a place. What they set stays for whatever follows. -/
def literal (x y : Tex.Scaled) (content : ByteArray) (writer : Writer) : Writer :=
  let writer := writer.moveOrigin (thousandths x) (thousandths (writer.height - y))
  { writer with out := (writer.out ++ content).push 10 }

/-- Writes operators outside text without moving the origin, which is where the last text or other literal has left it. -/
def pageLiteral (content : ByteArray) (writer : Writer) : Writer :=
  let writer := writer.endText
  { writer with out := (writer.out ++ content).push 10 }

/-- A literal that may stand inside a text object, unless what it sets would end with that. -/
def directLiteral (content : ByteArray) (writer : Writer) : Writer :=
  let writer := if writer.look.isEmpty then writer.endString else writer.endText
  { writer with out := (writer.out ++ content).push 10 }

/-- Draws an image or a form with its lower left corner at a place. -/
def draw (name : String) (across up : Decimal) (x y : Tex.Scaled) (writer : Writer) : Writer :=
  writer.endText.write "q " |>.number across.mantissa across.places |>.write "0 0 "
    |>.number up.mantissa up.places |>.place x y |>.write s!"cm /{name} Do Q\n"

/-- Rounds how much an image is stretched. The larger it is by itself, the more a small error would show. -/
def stretch (length : Tex.Scaled) (natural? : Option Tex.Scaled) : Decimal :=
  natural?.elim (.ofRatio (length * 25) 1644544 4) (.ofRatio length ·.toNat 6)

def mark (writer : Writer) (mark : Tex.Mark) : Writer :=
  match mark.asLiteral with
  | .glyph font code x y => writer.glyph font code x y
  | .rule x y width height => writer.rule x y width height
  | .literal x y content => writer.literal x y content
  | .pageLiteral content => writer.pageLiteral content
  | .directLiteral content => writer.directLiteral content
  | .image object x y width height =>
    match writer.drawables[object]? with
    | some image => writer.draw image.name (stretch width (image.size?.map (·.1))) (stretch height (image.size?.map (·.2))) x y
    | none => writer
  | .form object x y =>
    match writer.drawables[object]? with
    | some form => writer.draw form.name ⟨1, 0⟩ ⟨1, 0⟩ x (y + form.depth)
    | none => writer
  | .word font x y word => writer.word font x y word
  | .special .. | .hiddenSpace .. | .hiddenSpaces _ | .source .. => writer

end Writer

/-- The content stream of a page. -/
def ofPage (faces : Array Face) (wordFaces : Array (Option WordFace)) (drawables : Std.HashMap Nat Drawable) (page : Tex.Page) : ByteArray :=
  (page.marks.foldl (init := ({ faces, wordFaces, drawables, height := page.height } : Writer)) Writer.mark).endText.out

end Pdf.Content

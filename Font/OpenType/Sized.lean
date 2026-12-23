import Font.OpenType.Bidi
import Font.OpenType.FontName
import Font.OpenType.Measures
import Font.OpenType.Shape
import Font.OpenType.Word

/-!
# Fonts at a size

What a document gets from `\font` in XeTeX: an OpenType font at a size, with options. The engine asks it for words and for
lengths, which are all in scaled points. XeTeX counts in single precision on the way there, and so does this, since a line can
break elsewhere for a single scaled point.
-/

namespace Font.OpenType

/-- Turns points into scaled points as XeTeX does, which adds a half and drops the decimals, also from negative numbers. -/
def scaled (points : Float) : Int := (points * 65536 + 0.5).toInt64.toInt

/-- Turns scaled points into points. -/
def unscaled (length : Int) : Float := .ofInt length / 65536

/-- The space around a glyph, in scaled points. -/
structure GlyphBox where
  /-- How far its outline begins to the right of where the glyph starts. It can be negative. -/
  left : Int
  /-- How far its outline ends to the left of where the next glyph starts. It can be negative. -/
  right : Int
  height : Int
  depth : Int
deriving BEq, Inhabited, Repr

/-- How texts in a script are shaped, by their direction. -/
structure ScriptPlans where
  script : Tag
  leftToRight : Thunk Plan
  rightToLeft : Thunk Plan

/-- An OpenType font at a size, with the options that a document gave it. -/
structure SizedFont where
  face : Face
  /-- What `\fontname` shows, and what tells fonts apart: two fonts are the same if they have the same name and size. -/
  name : String
  size : Int
  /-- The size that the font is made for, or 10 points if it doesn't say. -/
  designSize : Int
  options : Options
  /-- What is added between glyphs. The engine adds it to an italic correction as well. -/
  letterspace : Int
  /-- How far letters go up and down from the baseline. All words are as high and as deep as this while
  `\XeTeXuseglyphmetrics` is off. -/
  height : Int
  depth : Int
  /-- What `\fontdimen` gives, from its number 1 on: the slant, a space, how much it stretches and shrinks, the height of small
  letters, the size, the space to add after a sentence, and the height of capitals. Fonts for mathematics go on with how many
  there are, and with everything in `MathConstant`. -/
  parameters : Array Int
  /-- What is used for the script that the options name, or for texts without letters if there is none. -/
  mainPlans : ScriptPlans
  /-- What is used for all scripts if the options don't name one. -/
  plans : Array ScriptPlans

namespace SizedFont

variable (font : SizedFont)

def sizeInPoints : Float32 := (unscaled font.size).toFloat32

/-- Turns the font's units into points. -/
@[inline] def points (units : Float32) : Float32 :=
  units * font.sizeInPoints / font.face.unitsPerEm.toFloat32

/-- Turns the font's units into scaled points. -/
def length (units : Int) : Int := scaled (font.points units.toFloat32).toFloat

/-- The font's glyph for a character, or 0 if it has none. -/
def glyph (char : UInt32) : GlyphId := font.face.glyph char

/-- How far a glyph moves the pen. -/
def advance (glyph : GlyphId) : Int :=
  scaled (font.options.extend * font.points (font.face.advance glyph).toFloat32).toFloat

/-- The space around a glyph, as `\XeTeXglyphbounds` gives it. -/
def box (glyph : GlyphId) : GlyphBox :=
  let { extend, .. } := font.options
  let { left, bottom, right, top } := (font.face.box? glyph).getD {}
  let width := font.points (font.face.advance glyph).toFloat32
  { left := scaled (font.points left.toFloat32 * extend).toFloat
    right := scaled ((width - font.points right.toFloat32) * extend).toFloat
    height := scaled (font.points top.toFloat32).toFloat
    depth := scaled (-font.points bottom.toFloat32).toFloat }

/-- How far a glyph sticks out over the place where the next one starts, which is what `\/` adds. Mathematics has an italic
correction of its own. -/
def italicCorrection (glyph : GlyphId) : Int :=
  let right := font.points ((font.face.box? glyph).getD {}).right.toFloat32
  let width := font.points (font.face.advance glyph).toFloat32
  if right > width then scaled (font.options.extend * (right - width)).toFloat else 0

/-- The height and depth of a character as `\fontcharht` and `\fontchardp` give them. Letters that go beyond a line by less than
a 25th of the size are taken to end there. `parameters` are those that the document may have changed. -/
def charSize (char : UInt32) (parameters : Array Int := font.parameters) : Int × Int :=
  let { height, depth, .. } := font.box (font.glyph char)
  let parameter (number : Nat) : Int := parameters.getD (number - 1) 0
  let snap (length line : Int) : Int := if (length - line).natAbs ≤ (parameter 6).tdiv 25 then line else length
  (snap (snap (snap height 0) (parameter 5)) (parameter 8), snap depth 0)

/-- What `\fontcharic` gives for a character. -/
def charItalicCorrection (char : UInt32) : Int :=
  font.letterspace + max 0 (-(font.box (font.glyph char)).right)

/-- The plan for a text that runs in one direction. Without an option for it, the script is that of its first letter. -/
private def plan (text : Array UInt32) (isRightToLeft : Bool) : Plan :=
  let { mainPlans, plans, .. } := font
  let plans := if plans.isEmpty then mainPlans else
    let script := Script.ofText text
    (plans.find? (·.script == script)).getD mainPlans
  (if isRightToLeft then plans.rightToLeft else plans.leftToRight).get

/-- Glyphs that follow each other, and how far they have moved the pen. -/
private structure Line where
  glyphs : Array PlacedGlyph := #[]
  x : Float := 0
  y : Float := 0
  /-- Whether each glyph moves the pen. -/
  moves : Array Bool := #[]

/-- Adds the part of a text that runs in one direction. -/
private def addRun (text : Array UInt32) (line : Line) (run : Bidi.Run) : Line :=
  let { start, stop, isRightToLeft } := run
  let part := text.extract start stop
  let seen := 5
  let buffer := (font.plan part isRightToLeft).shape part (text.extract (start - seen) start).reverse (text.extract stop (stop + seen))
  go buffer start buffer.glyphs.size 0 0 0 line
where
  /-- Where the pen's place in the font's units is on the page, in points. -/
  place (x y : Float32) : Float32 × Float32 :=
    let { extend, slant, isVertical, .. } := font.options
    let (x, y) := if isVertical then (-font.points y, font.points x) else (font.points x, -font.points y)
    (if extend != 1 || slant != 0 then x * extend - y * slant else x, y)
  go (buffer : Buffer) (start : Nat) : (left i : Nat) → (x y : Float32) → Line → Line
    | 0, _, x, y, line =>
      let (x, y) := place x y
      { line with x := line.x + x.toFloat, y := line.y + y.toFloat }
    | left + 1, i, x, y, line =>
      let { xAdvance, yAdvance, xOffset, yOffset, .. } := buffer.positions[i]!
      let { id, cluster, .. } := buffer.glyphs[i]!
      let (left', down) := if font.options.isVertical then place (x - xOffset.toFloat32) (y + yOffset.toFloat32)
        else place (x + xOffset.toFloat32) (y + yOffset.toFloat32)
      let glyph : PlacedGlyph := {
        id, cluster := start + cluster.toNat, x := scaled (left'.toFloat + line.x), y := scaled (down.toFloat + line.y) }
      let advance := if font.options.isVertical then yAdvance else xAdvance
      go buffer start left (i + 1) (x + xAdvance.toFloat32) (y + yAdvance.toFloat32)
        { line with glyphs := line.glyphs.push glyph, moves := line.moves.push (scaled (font.points advance.toFloat32).toFloat != 0) }

/-- Adds the space between glyphs that an option asks for, and returns how much it is in all. Marks stay with their letters. -/
private def spread (line : Line) : Array PlacedGlyph × Int :=
  let { letterspace, .. } := font
  if letterspace == 0 then (line.glyphs, 0) else
  let (glyphs, shift) := line.glyphs.size.fold (init := (line.glyphs, 0)) fun i _ (glyphs, shift) =>
    let shift := if !line.moves[i]! && shift != 0 then shift - letterspace else shift
    (glyphs.modify i fun glyph => { glyph with x := glyph.x + shift }, shift + letterspace)
  (glyphs, if shift != 0 then shift - letterspace else 0)

/-- Sets a text. These are the characters after `mapping` has replaced them, and they stay on one line. If `usesBoxes`, the
word is as high and as deep as its glyphs, and else all words of the font are the same. LaTeX wants the former, by
`\XeTeXuseglyphmetrics`. -/
def word (text : Array UInt32) (usesBoxes : Bool := true) : Word :=
  let isRightToLeft := Script.isRightToLeft? (Script.ofTag font.options.script) == some true
  let line := (Bidi.split text isRightToLeft).foldl (init := {}) (font.addRun text)
  let (glyphs, more) := font.spread line
  let width := scaled line.x + more
  if !usesBoxes || glyphs.isEmpty then { text, glyphs, width, height := font.height, depth := font.depth }
  else
    let (low, high) := glyphs.foldl (init := ((65536 : Float32), (-65536 : Float32))) fun (low, high) glyph =>
      let { bottom, top, .. } := (font.face.box? glyph.id).getD {}
      let y := (unscaled (-glyph.y)).toFloat32
      (min low (y + font.points bottom.toFloat32), max high (y + font.points top.toFloat32))
    { text, glyphs, width, height := scaled high.toFloat, depth := -scaled low.toFloat }

/-- The size that a font is made for. -/
private def designSizeOf (face : Face) : Int :=
  scaled (face.sizeRange?.elim 10 fun range => range.designSize.toFloat * 72.27 / 72 / 10)

/-- Makes a font of a size. `name` is what `\fontname` is to show. A negative size is that part of the size that the font is made
for, in thousandths. -/
def make (face : Face) (name : String) (options : Options) (size : Int) : SizedFont :=
  let designSize := designSizeOf face
  let size := if size < 0 then designSize * -size / 1000 else size
  let { ascent, descent, capHeight, xHeight, italicAngle, .. } := face.measures
  let plans (script : Tag) : ScriptPlans :=
    let plan (direction : Direction) : Thunk Plan :=
      .mk fun _ => .make face script options.language (if options.isVertical then .topToBottom else direction) options.features
    { script, leftToRight := plan .leftToRight, rightToLeft := plan .rightToLeft }
  let script := Script.ofTag options.script
  let font : SizedFont := {
    face, name, options, size, designSize, parameters := #[], height := 0, depth := 0
    letterspace := (options.letterspace.toFloat / 100 * .ofInt size).toInt64.toInt
    mainPlans := plans script, plans := if script == 0 then Characters.scripts.get.map plans else #[] }
  let ascender := font.length ascent
  let heightOf (char : Char) (otherwise : Int) : Int := match font.glyph char.toNat.toUInt32 with
    | 0 => otherwise
    | glyph => (font.box glyph).height
  let orElse (length other : Int) : Int := if length == 0 then other else length
  let angle := (Float.ofInt italicAngle / 65536).toFloat32
  let slant := scaled (Float.tan (-angle.toFloat * 3.14159265358979323846 / 180))
  let space := (font.word #[0x20] false).width + font.letterspace
  let forMath := face.mathConstants.mapIdx fun i value => if [0, 1, 55].contains i then value else font.length value
  { font with
    height := ascender, depth := -font.length descent
    parameters := #[
      scaled (unscaled slant * options.extend.toFloat + options.slant.toFloat), space, space.tdiv 2, space.tdiv 3,
      orElse (font.length xHeight) (heightOf 'x' (ascender.tdiv 2)), size, space.tdiv 3,
      orElse (font.length capHeight) (heightOf 'X' ascender)] ++ if face.isMath then #[65] ++ forMath else #[] }

end SizedFont

end Font.OpenType

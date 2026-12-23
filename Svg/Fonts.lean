import Font.OpenType.Subset
import Svg.Scope

/-!
# Fonts

Finds the fonts that a drawing names, and others for what they lack.
-/

namespace Svg

open Font.OpenType (Word)
open Pdf (Matrix Path Rectangle)

private def fontSize : Int := 10 * 65536

/-- The fonts to look in for a character that others lack, the best one first. They are large, and may have to be fetched. -/
private def lastResorts (char : Char) : List String :=
  let isIn (ranges : List (Nat × Nat)) : Bool := ranges.any fun (first, last) => first ≤ char.toNat && char.toNat ≤ last
  /- Each font has characters of its own here, such as icons. -/
  if isIn [(0xE000, 0xF8FF)] then []
  /- Korean. -/
  else if isIn [(0x1100, 0x11FF), (0x3130, 0x318F), (0xAC00, 0xD7A3)] then ["[UnDotum.ttf]"]
  /- Japanese and traditional Chinese, and then simplified Chinese. -/
  else if isIn [(0x2E80, 0x9FFF), (0xF900, 0xFAFF), (0xFE30, 0xFE4F), (0xFF00, 0xFFEF), (0x20000, 0x3FFFF)] then
    ["[HaranoAjiGothic-Regular.otf]", "[LXGWNeoXiHei.ttf]"]
  else if isIn [(0x1F000, 0x1FAFF)] then ["[NotoEmoji-Regular.ttf]"]
  else ["[DejaVuSans.ttf]", "[FreeSerif.otf]", "[NotoEmoji-Regular.ttf]"]

/-- What a name for any font of a kind stands for. -/
private def usual (family : String) : String :=
  match family.toLower with
  | "sans-serif" | "sans" | "system-ui" | "ui-sans-serif" => "DejaVu Sans"
  | "serif" | "ui-serif" => "DejaVu Serif"
  | "monospace" | "ui-monospace" => "DejaVu Sans Mono"
  | _ => family

/-- Tells the author about a font. LaTeX sets its texts in others, so then this would mean nothing. -/
private def mention (text : String) (advice : String := "") : DrawM Unit := do
  unless (← read).forLatex do remark text advice

/-- Looks for a font. The error is what to tell the author if TeX Live has it in a package that isn't here. -/
private def search (name : String) : DrawM (Except String (Option Nat)) := do
  let { library, fonts, .. } ← get
  let family := (name.takeWhile (· != '/')).copy
  let family := (← library.spelled? family).getD family
  let opened? ← try library.open? (family ++ (name.dropWhile (· != '/')).copy) fontSize
    catch problem => return .error (toString problem)
  let some opened := opened? | return .ok none
  modify ({ · with fonts := fonts.push (.of opened) })
  return .ok fonts.size

/-- Opens a font by what `\font` in XeTeX would call it, except that capital letters mean nothing. -/
private def open? (name : String) : DrawM (Option Nat) := do
  let found ← match (← get).known[name]? with
    | some known => pure known
    | none =>
      let found ← search name
      modify fun state => { state with known := state.known.insert name found }
      pure found
  match found with
  | .ok number? => return number?
  | .error problem =>
    let text :: advice := problem.splitOn ". " | return none
    mention text (". ".intercalate advice)
    return none

/-- Whether a family is here, or one that can take its place. -/
private def isHere (family : String) : DrawM Bool := return (← open? s!"{usual family}/").isSome

private def has (font : Nat) (char : Char) : DrawM Bool := return ((← get).fonts[font]?).any (·.opened.font.glyph char.val != 0)

/-- What the fonts of a style are called, the best one first. -/
private def namesOf (style : Style) : List String :=
  let slant := if style.isItalic || style.isSlanted then "I" else ""
  let bold := if style.weight ≥ 600 then "B" else ""
  let weights := [(1, "Thin"), (2, "ExtraLight"), (3, "Light"), (5, "Medium"), (6, "SemiBold"), (8, "ExtraBold"), (9, "Black")]
  let weight := weights.lookup (style.weight / 100)
  style.families.flatMap fun family =>
    weight.toList.map (s!"{usual family} {·}/{slant}") ++ [s!"{usual family}/{bold}{slant}"]

/-- Chooses fonts for some letters of a style. Each letter has the first font that the style names and that has it. Those that are
in none of them get the same font, if there is one for all of them. -/
private def chosen (style : Style) (chars : Array Char) : DrawM (Array Nat) := do
  let mut found : Array (Option Nat) := chars.map fun _ => none
  let mut first? : Option Nat := none
  let slant := if style.isItalic || style.isSlanted then "I" else ""
  for name in namesOf style ++ [s!"DejaVu Sans/{if style.weight ≥ 600 then "B" else ""}{slant}"] do
    if first?.isSome && found.all (·.isSome) then break
    let some font ← open? name | continue
    first? := first?.or font
    found ← (chars.zip found).mapM fun (char, known?) => do
      return if known?.isNone && (← has font char) then some font else known?
  let lacking := (chars.zip found).filterMap fun (char, font?) => if font?.isNone then some char else none
  if lacking.isEmpty then return found.map (·.getD 0)
  let fontFor? (names : List String) (chars : Array Char) : DrawM (Option Nat) := names.findSomeM? fun name => do
    let some font ← open? name | return none
    return if ← chars.allM (has font) then some font else none
  let common? ← fontFor? (lacking.toList.flatMap lastResorts).eraseDups lacking
  (chars.zip found).mapM fun (char, font?) => do
    if let some font := font?.or common? then return font
    return ((← fontFor? (lastResorts char) #[char]).or first?).getD 0

/-- The fonts for some letters of a style. The author hears of those that aren't here. -/
def fontsFor (style : Style) (chars : Array Char) : DrawM (Array Nat) := do
  if let some family := style.families.head? then
    unless ← style.families.anyM isHere do mention s!"{family} isn't installed, so DejaVu Sans is used instead"
  let found ← chosen style chars
  let { fonts, .. } ← get
  for font in found.toList.eraseDups do ((fonts[font]?).bind (·.opened.substitution?)).forM mention
  return found

/-- Families for which others stand in whose letters are wider. -/
private def narrow : List String := ["trebuchet ms", "verdana"]

/-- Whether another font stands in for the one that a style names first, and has wider letters than the author has seen. -/
def isReplaced (style : Style) : DrawM Bool := do
  let some family := style.families.head? | return false
  return usual family != family || narrow.contains family.toLower || !(← isHere family)

/-- How far the letters of a font reach above and below the line that they stand on, and how far apart its lines are. -/
structure Measures where
  ascent : Float := 0
  descent : Float := 0
  gap : Float := 0

/-- What the fonts say for which those of TeX Gyre stand in, as parts of their size. These have more room around their letters. -/
private def replaced : List (String × Measures) := [
  ("texgyreheros", ⟨0.905, 0.212, 0.033⟩), ("texgyretermes", ⟨0.891, 0.216, 0.042⟩), ("texgyrecursor", ⟨0.833, 0.3, 0⟩)]

/-- The measures of the first font that a style has. Browsers make whole pixels of them. -/
def measuresFor (style : Style) : DrawM Measures := do
  let number := (← chosen style #[' '])[0]?.getD 0
  let some font := (← get).fonts[number]? | return {}
  let { file, font := { face, .. }, .. } := font.opened
  let known? := (replaced.find? fun (name, _) => file.startsWith name).map (·.2)
  let { ascent, descent, gap } := known?.getD <|
    let { ascent, descent, lineGap, .. } := face.measures
    let part (length : Int) : Float := .ofInt length / face.unitsPerEm.toFloat
    { ascent := part ascent, descent := -part descent, gap := part lineGap }
  let pixels (part : Float) : Float := (part * style.fontSize).round
  return { ascent := pixels ascent, descent := pixels descent, gap := pixels gap }

/-! ## Glyphs -/

/-- What glyphs look like in a space whose unit is the font's size. -/
def outline (font : UsedFont) (word : Word) : Path :=
  let size := Float.ofInt font.opened.font.size
  word.glyphs.flatMap fun glyph =>
    (font.outlines.get.outline glyph.id.toNat).transform (.translate (.ofInt glyph.x / size) (-.ofInt glyph.y / size))

/-- The rectangle around glyphs once a matrix has moved them. Those that show nothing still have a place. -/
def inkOf (font : UsedFont) (word : Word) (matrix : Matrix) : Rectangle :=
  let { face, size, .. } := font.opened.font
  let size := Float.ofInt size
  let isUpright := matrix.b == 0 && matrix.c == 0 || matrix.a == 0 && matrix.d == 0
  let units := face.unitsPerEm.toFloat
  let area := word.glyphs.foldl (init := none) fun area glyph =>
    let place := .translate (.ofInt glyph.x / size) (-.ofInt glyph.y / size) * matrix
    let box := (face.box? glyph.id).getD {}
    let ink := if isUpright then
        some (({ left := box.left.toFloat / units, low := box.bottom.toFloat / units
                 right := box.right.toFloat / units, high := box.top.toFloat / units } : Rectangle).transform place)
      else if box.width == 0 then some { left := place.e, low := place.f, right := place.e, high := place.f }
      else Area.ofPath ((font.outlines.get.outline glyph.id.toNat).transform place)
    Area.union area ink
  area.getD { left := matrix.e, low := matrix.f, right := matrix.e, high := matrix.f }

end Svg

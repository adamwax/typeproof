import Tex.Dvipdfmx.Resources

/-!
# Colours

`color push` and its relatives come from `dvips`, and `pdf:bc` from `dvipdfm`. Both work on one stack, which goes on from page to
page. The colours in effect are written again wherever PDF has gone back to older ones.
-/

namespace Tex.Dvipdfmx

open Engine (TexM addMark)

/-- The operators for a colour. Numbers for a space of its own refer to that as `/XC` and its object. -/
private def Color.operators (color : Color) (isArea : Bool) : ByteArray :=
  let { parts, space? } := color
  let pick (line area : String) : String := if isArea then area else line
  let start := space?.elim "" fun space => s!"/XC{space} {pick "CS" "cs"} "
  let operator := if space?.isSome then pick "SCN" "scn" else match parts.size with
    | 1 => pick "G" "g"
    | 3 => pick "RG" "rg"
    | _ => pick "K" "k"
  parts.foldl (init := start.toUTF8) (fun out part => (Pdf.Serialize.decimal part out).push 32) ++ operator.toUTF8

/-- Writes the colours in effect. -/
def showColors : TexM Unit := do
  let { line, area } := (← specials).colors
  for color in [line, area] do
    if let some space := color.space? then
      useResources ⟨#[("ColorSpace", .dict ⟨#[(s!"XC{space}", .ref space 0)]⟩)]⟩
  addMark (.directLiteral ((line.operators false).push 32 ++ area.operators true))

private def setColors (colors : Colors) (saved : List Colors) : TexM Unit := do
  changeSpecials ({ · with colors, savedColors := saved })
  showColors

private def pushColors (colors : Colors) : TexM Unit := do
  let state ← specials
  setColors colors (state.colors :: state.savedColors)

private def popColors : TexM Unit := do
  match (← specials).savedColors with
  | colors :: saved => setColors colors saved
  | [] => warn "Color stack underflow. Just ignore."

/-! ## Reading colours -/

/-- The names that `dvips` knows, with their inks, or with one number for gray. -/
private def names : Thunk (Std.HashMap String Color) := .mk fun _ =>
  let entries := ("GreenYellow 0.15 0 0.69 0, Yellow 0 0 1 0, Goldenrod 0 0.10 0.84 0, Dandelion 0 0.29 0.84 0, Apricot 0 0.32 0.52 0, "
    ++ "Peach 0 0.50 0.70 0, Melon 0 0.46 0.50 0, YellowOrange 0 0.42 1 0, Orange 0 0.61 0.87 0, BurntOrange 0 0.51 1 0, "
    ++ "Bittersweet 0 0.75 1 0.24, RedOrange 0 0.77 0.87 0, Mahogany 0 0.85 0.87 0.35, Maroon 0 0.87 0.68 0.32, "
    ++ "BrickRed 0 0.89 0.94 0.28, Red 0 1 1 0, OrangeRed 0 1 0.50 0, RubineRed 0 1 0.13 0, WildStrawberry 0 0.96 0.39 0, "
    ++ "Salmon 0 0.53 0.38 0, CarnationPink 0 0.63 0 0, Magenta 0 1 0 0, VioletRed 0 0.81 0 0, Rhodamine 0 0.82 0 0, "
    ++ "Mulberry 0.34 0.90 0 0.02, RedViolet 0.07 0.90 0 0.34, Fuchsia 0.47 0.91 0 0.08, Lavender 0 0.48 0 0, "
    ++ "Thistle 0.12 0.59 0 0, Orchid 0.32 0.64 0 0, DarkOrchid 0.40 0.80 0.20 0, Purple 0.45 0.86 0 0, Plum 0.50 1 0 0, "
    ++ "Violet 0.79 0.88 0 0, RoyalPurple 0.75 0.90 0 0, BlueViolet 0.86 0.91 0 0.04, Periwinkle 0.57 0.55 0 0, "
    ++ "CadetBlue 0.62 0.57 0.23 0, CornflowerBlue 0.65 0.13 0 0, MidnightBlue 0.98 0.13 0 0.43, NavyBlue 0.94 0.54 0 0, "
    ++ "RoyalBlue 1 0.50 0 0, Blue 1 1 0 0, Cerulean 0.94 0.11 0 0, Cyan 1 0 0 0, ProcessBlue 0.96 0 0 0, "
    ++ "SkyBlue 0.62 0 0.12 0, Turquoise 0.85 0 0.20 0, TealBlue 0.86 0 0.34 0.02, Aquamarine 0.82 0 0.30 0, "
    ++ "BlueGreen 0.85 0 0.33 0, Emerald 1 0 0.50 0, JungleGreen 0.99 0 0.52 0, SeaGreen 0.69 0 0.50 0, Green 1 0 1 0, "
    ++ "ForestGreen 0.91 0 0.88 0.12, PineGreen 0.92 0 0.59 0.25, LimeGreen 0.50 0 1 0, YellowGreen 0.44 0 0.74 0, "
    ++ "SpringGreen 0.26 0 0.76 0, OliveGreen 0.64 0 0.95 0.40, RawSienna 0 0.72 1 0.45, Sepia 0 0.83 1 0.70, "
    ++ "Brown 0 0.81 1 0.60, Tan 0.14 0.42 0.56 0, Gray 0.5, Black 0, White 1").splitOn ", "
  .ofList <| entries.filterMap fun entry =>
    match entry.splitOn " " with
    | name :: parts => some (name, {
        parts := parts.toArray.filterMap fun part => (Pdf.Syntax.number? part.toUTF8 0).bind (toDecimal? ·.1) })
    | [] => none

private def readParts (count : Nat) : SpecialM Color := return { parts := ← (Array.range count).mapM fun _ => readNumber }

/-- The colour of a hue, a saturation and a brightness, each from 0 to 1. -/
private def ofHue (hue saturation brightness : Float) : Color :=
  let part (shift : Float) : Pdf.Decimal :=
    let sixth := (hue - hue.floor) * 6 + shift
    let sixth := if sixth >= 6 then sixth - 6 else sixth
    /- One side of a trapezoid that is 1 from the first to the third sixth, and 0 from the fourth to the sixth. -/
    let share := max 0 (min 1 (min sixth (4 - sixth)))
    .ofFloat (brightness * (1 - saturation * (1 - share))) 5
  { parts := #[part 2, part 0, part 4] }

/-- Reads a colour as `dvips` has it: a model and its numbers, or a name. -/
def readColor : SpecialM Color := do
  match ← readWord with
  | "gray" => readParts 1
  | "rgb" => readParts 3
  | "cmyk" => readParts 4
  | "hsb" => return ofHue (← readFloat) (← readFloat) (← readFloat)
  | name =>
    let some color := names.get[name]? | throw s!"Unknown color: {name}"
    return color

/-- Reads a colour as `dvipdfm` has it: numbers in brackets, perhaps after the name of a space for them, or one for a gray. -/
def readPdfColor : SpecialM Color := do
  let space? ← (← readName?).mapM fun name => objectNumber name
  if space?.isNone && (← nextByte) != '['.toUInt8 then
    if let some gray ← readNumber? then return { parts := #[gray] }
    return ← readColor
  let parts := (← readObject).toItems.filterMap toDecimal?
  if space?.isNone && ![1, 3, 4].contains parts.size then throw "Expecting one, three or four numbers for a color."
  return { parts, space? }

/-- Reads new colours for lines, for areas or for both. -/
private partial def readColors (colors : Colors) : SpecialM Colors := do
  match ← readKeyword? ["fill", "stroke"] with
  | some "fill" => readColors { colors with area := ← readPdfColor }
  | some _ => readColors { colors with line := ← readPdfColor }
  | none =>
    if (← nextByte) == 0 then return colors
    let color ← readPdfColor
    return { line := color, area := color }

/-! ## Commands -/

/-- Carries out what follows `color`. -/
def doColor : SpecialM Unit := do
  match ← readKeyword? ["push", "pop"] with
  | some "push" =>
    let color ← readColor
    pushColors { line := color, area := color }
  | some _ => popColors
  | none =>
    let color ← readColor
    setColors { line := color, area := color } []

/-- Carries out `background`, for this page and those after it. White means that there is none. -/
def doBackground (color : Color) : TexM Unit :=
  changeSpecials ({ · with background? := if color == { parts := #[⟨1, 0⟩] } then none else some color })

def beginColor : SpecialM Unit := do pushColors (← readColors (← specials).colors)

def setColor : SpecialM Unit := do
  let state ← specials
  setColors (← readColors state.colors) state.savedColors

def endColor : TexM Unit := popColors

/-- The operators that paint a page in the colour of its paper. -/
def Color.painting (color : Color) (width height : Float) : ByteArray :=
  let size := Pdf.Serialize.object (real height) ((Pdf.Serialize.object (real width) " 0 0 ".toUTF8).push 32)
  "q ".toUTF8 ++ color.operators true ++ size ++ " re f Q".toUTF8

end Tex.Dvipdfmx

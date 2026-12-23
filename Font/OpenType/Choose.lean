import Font.OpenType.FontName
import Font.OpenType.Names

/-!
# Choosing a font by its name

XeTeX takes the name of a font or of a family, and can then look in the family for a bold or an italic font, or for one that
is made for the size. This does the same, since `fontspec` finds the fonts of a document that way.
-/

namespace Font.OpenType

/-- Fonts that are used together. -/
private structure Family where
  /-- Each style with its font, in the order of their names. -/
  styles : Array (String × NamedFont)
  /-- The smallest and the largest value that a font of the family has. -/
  weights : Nat × Nat
  slants : Int × Int

namespace Family

/-- The family with a name, of which there can be none. If fonts have the same style, the first of them has it. -/
private def named (fonts : Array NamedFont) (name : String) : Family :=
  let members := fonts.filter (·.families.contains name)
  let styles := members.flatMap fun font => font.styles.map (·, font)
  let styles := styles.foldl (init := #[]) fun kept style => if kept.any (·.1 == style.1) then kept else kept.push style
  let range {α : Type} [Min α] [Max α] [Inhabited α] (value : NamedFont → α) : α × α :=
    let values := members.map value
    let first := values.getD 0 default
    (values.foldl min first, values.foldl max first)
  { styles := styles.insertionSort (·.1 < ·.1), weights := range (·.weight), slants := range (·.slant) }

/-- The font with the smallest difference. If several have it, it's the first of them. -/
private def closest? (family : Family) (difference : NamedFont → Nat) (isWanted : NamedFont → Bool := fun _ => true) :
    Option NamedFont :=
  (family.styles.filter (isWanted ·.2)).foldl (init := none) fun best? (_, font) =>
    match best? with
    | some best => if difference font < difference best then some font else some best
    | none => some font

/-- The font that comes closest to some looks. -/
private def like? (family : Family) (weight width : Nat) (slant : Int) : Option NamedFont :=
  family.closest? fun font =>
    let widths := ((font.width : Int) - width).natAbs
    ((font.slant.natAbs : Int) - slant.natAbs).natAbs * 2 + ((font.weight : Int) - weight).natAbs +
      if widths < 10 then widths * 200 else widths

private def first? (family : Family) (isWanted : NamedFont → Bool) : Option NamedFont :=
  (family.styles.find? (isWanted ·.2)).map (·.2)

/-- How much two fonts differ in all but how far they lean. -/
private def difference (one other : NamedFont) : Nat :=
  if one.weight == 0 && one.width == 0 then if one.isBold == other.isBold then 0 else 10000
  else
    let widths := ((one.width : Int) - other.width).natAbs
    ((one.weight : Int) - other.weight).natAbs + if widths < 10 then widths * 50 else widths

/-- The font for a text that is neither bold nor italic. -/
private def regular? (family : Family) : Option NamedFont :=
  let regular := family.styles.filter (·.2.isRegular)
  -- A family can have an ornament that says it's regular, too.
  let byName? := if regular.size == 1 then none else
    ["Regular", "Plain", "Normal", "Roman"].findSome? fun style => (family.styles.find? (·.1 == style)).map (·.2)
  byName? <|> regular[0]?.map (·.2) <|> family.like? 80 100 0

/-- The italic font that goes with a font, or the upright one if the font is italic itself. -/
private def italic (family : Family) (font : NamedFont) : NamedFont :=
  let ((lightest, heaviest), (least, most)) := (family.weights, family.slants)
  let leaning (slant : Int) : NamedFont := (family.like? font.weight font.width slant).getD font
  let best := if font.slant < most then leaning most else font
  let best := if best == font && font.slant > least then leaning least else best
  let best := if lightest == heaviest && best.isBold != font.isBold then
      -- The weights say nothing here.
      (family.first? fun other => other.isBold == font.isBold && other.isItalic != font.isItalic).getD best
    else best
  if best != font then best else
  let best? := if lightest == heaviest
    then family.first? fun other => other.isItalic != font.isItalic && other.isBold == font.isBold
    else family.closest? (difference · font) (·.isItalic != font.isItalic)
  best?.getD font

/-- The bold font that goes with a font. -/
private def bold (family : Family) (font : NamedFont) : NamedFont :=
  let ((lightest, heaviest), (least, most)) := (family.weights, family.slants)
  let best := if font.weight < heaviest then
      let best := (family.like? (font.weight + (heaviest - lightest) / 2 + 1) font.width font.slant).getD font
      if least == most then (family.closest? (difference · best) (·.isItalic == font.isItalic)).getD best else best
    else font
  if best == font && !font.isBold then
    (family.first? fun other => other.isItalic == font.isItalic && other.isBold).getD font
  else best

/-- The font for a size in points, of those that are the same but for the sizes that they are made for. -/
private def sized (family : Family) (font : NamedFont) (size : Float) : NamedFont :=
  let points (size : Nat) : Float := size.toFloat * 72.27 / 72 / 10
  /- How far the size is from those that a font is made for. -/
  let miss? (other : NamedFont) : Option Float := do
    let { smallest, largest, family, .. } ← other.sizes?
    guard (family != 0 && some family == font.sizes?.map (·.family))
    return max (points smallest - size) (size - points largest)
  match miss? font with
  | some miss =>
    if size ≤ 0 || miss ≤ 0 then font else
    (family.styles.foldl (init := (font, miss)) fun (best, least) (_, other) =>
      match miss? other with
      | some miss => if least > 0 && miss < least then (other, miss) else (best, least)
      | none => (best, least)).1
  | none => font

end Family

/-- What stands between a slash and the options of a font's name. -/
private structure Variant where
  isBold : Bool := false
  isItalic : Bool := false
  /-- The size to choose a font for, in points. -/
  size? : Option Float := none
  /-- What XeTeX keeps of it in the name of the font. -/
  rest : List String := []

private def Variant.ofString (text : String) : Variant :=
  (text.splitOn "/").foldl (init := {}) fun variant part =>
    let keep (name : String) : Variant := { variant with rest := variant.rest ++ [name] }
    if part.startsWith "AAT" then keep "AAT"
    else if part.startsWith "ICU" || part.startsWith "OT" then keep "OT"
    else if part.startsWith "GR" then keep "GR"
    else if part.startsWith "S" then
      { variant with size? := some (Options.number ((part.drop 1).dropPrefix "=").toString.toList) }
    else
      let codes := part.toList.takeWhile fun code => code == 'B' || code == 'I'
      { variant with isBold := variant.isBold || codes.contains 'B', isItalic := variant.isItalic || codes.contains 'I' }

/-- Finds the font that XeTeX takes for a name with a variant such as `BI`, at a size in points. The size is negative if it's a
part of the one that the font is made for. The answer also has what XeTeX keeps of the variant. If several fonts have a name, the
first of them has it. -/
def choose? (fonts : Array NamedFont) (name variant : String) (size : Float) : Option (NamedFont × String) := do
  let ofFamily? : Option NamedFont := do
    let (family, rest) := name.toList.span (· != '-')
    let (family, style) := (String.ofList family, String.ofList (rest.drop 1))
    guard (!family.isEmpty && !style.isEmpty)
    fonts.find? fun font => font.families.contains family && font.styles.contains style
  let named? := fonts.find? (·.fullNames.contains name) <|> ofFamily? <|> fonts.find? (·.postScriptName == name)
  let font ← named? <|> (Family.named fonts name).regular?
  let family := Family.named fonts (font.families.getD 0 "")
  let variant := Variant.ofString variant
  let designSize := ((named?.bind (·.sizes?)).map (·.designSize)).elim 10 fun size => size.toFloat * 72.27 / 72 / 10
  let size := variant.size?.getD size
  let font := if variant.isItalic then family.italic font else font
  let font := if variant.isBold then family.bold font else font
  return (family.sized font (if size < 0 then designSize else size), "/".intercalate variant.rest)

end Font.OpenType

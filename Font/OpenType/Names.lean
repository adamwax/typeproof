import Font.OpenType.Measures

/-!
# What fonts are called

A document can name a font by a file, or by one of the names that the file gives it: `TeX Gyre Pagella Bold`, or
`TeXGyrePagella-Bold`, or `TeX Gyre Pagella` for a family, of which options then choose a font.
-/

namespace Font.OpenType

open Pdf (word16 signed16)
open Pdf.Syntax (byteAt)

/-- What the names of files with OpenType fonts end in. XeTeX tries these endings in this order. -/
def fileEndings : List String := [".otf", ".ttf", ".ttc"]

/-- What tells a font from others, as its file says it. -/
structure NamedFont where
  /-- The file, and which of its fonts it is, counted from 0. -/
  file : String
  number : Nat
  postScriptName : String
  /-- Names of the font, of its family, and of its style in the family. There can be several of each, in other languages. -/
  fullNames : Array String
  families : Array String
  styles : Array String
  /-- How heavy and how wide its letters are. A normal font has a weight of 400 and a width of 5. -/
  weight : Nat
  width : Nat
  /-- How far letters lean to the right, in thousandths of their height. -/
  slant : Int
  isRegular : Bool
  isBold : Bool
  isItalic : Bool
  sizes? : Option SizeRange
  /-- The package of TeX Live that has the font, or nothing if that isn't known. -/
  package : String := ""
deriving BEq, Inhabited, Repr

namespace NamedFont

/-- The characters for the bytes from 128 on in old names, which are for a Macintosh. -/
private def macintosh : Array Char :=
  ("ÄÅÇÉÑÖÜáàâäãåçéèêëíìîïñóòôöõúùûü†°¢£§•¶ß®©™´¨≠ÆØ∞±≤≥¥µ∂∑∏π∫ªºΩæø¿¡¬√ƒ≈∆«»…\u00a0ÀÃÕŒœ–—“”‘’÷◊ÿŸ⁄€‹›ﬁﬂ" ++
    "‡·‚„‰ÂÊÁËÈÍÎÏÌÓÔ\uf8ffÒÚÛÙıˆ˜¯˘˙˚¸˝˛ˇ").toList.toArray

/-- A record of the table `name`. -/
private structure Name where
  platform : Nat
  encoding : Nat
  language : Nat
  kind : Nat
  start : Nat
  stop : Nat

private def Name.isMacintosh (name : Name) : Bool := name.platform == 1 && name.encoding == 0 && name.language == 0

private def Name.text (data : ByteArray) (name : Name) : String :=
  let { start, stop, .. } := name
  if name.platform == 1 then
    .ofList <| (List.range' start (stop - start)).map fun i =>
      let byte := byteAt data i
      if byte < 128 then plain (Char.ofNat byte.toNat) else macintosh.getD (byte.toNat - 128) '?'
  else utf16 ((stop - start) / 2) start ""
where
  /-- A list of names has a line for each font, and a character between names. -/
  plain (char : Char) : Char := if char < ' ' || char == '|' then ' ' else char
  utf16 : Nat → Nat → String → String
    | 0, _, text => text
    | count + 1, position, text =>
      let unit := word16 data position
      let next := word16 data (position + 2)
      if 0xD800 ≤ unit && unit < 0xDC00 && count > 0 && 0xDC00 ≤ next && next < 0xE000 then
        utf16 (count - 1) (position + 4) (text.push (Char.ofNat (0x10000 + (unit - 0xD800) * 1024 + (next - 0xDC00))))
      else utf16 count (position + 2) (text.push (if 0xD800 ≤ unit && unit < 0xE000 then '\uFFFD' else plain (Char.ofNat unit)))
  termination_by count => count

/-- The names in a font that aren't empty. -/
private def namesOf (face : Face) : Array Name := Id.run do
  let { data, .. } := face
  let some (table, stop) := face.table? (tag "name") | return #[]
  let texts := table + word16 data (table + 4)
  let mut found := #[]
  for i in [0:word16 data (table + 2)] do
    let field (k : Nat) : Nat := word16 data (table + 6 + 12 * i + 2 * k)
    let start := texts + field 5
    if field 4 != 0 && start + field 4 ≤ stop then
      found := found.push { platform := field 0, encoding := field 1, language := field 2, kind := field 3, start, stop := start + field 4 }
  return found

/-- The name for PostScript, which every font has once. The one for Windows is better. -/
private def postScriptName? (data : ByteArray) (names : Array Name) : Option String := do
  let names := (names.filter (·.kind == 6)).reverse
  let isForWindows (name : Name) : Bool := name.platform == 3 && name.encoding ≤ 1 && name.language == 0x409
  let text? (isWanted : Name → Bool) : Option String := do
    let text := (← names.find? isWanted).text data
    guard (text.all fun char => '!' ≤ char && char ≤ '~' && !"[](){}<>/%".contains char)
    return text
  text? isForWindows <|> text? (·.isMacintosh)

/-- The names of one kind, without repetition. The one for a Macintosh comes first. -/
private def ofKind (data : ByteArray) (names : Array Name) (kind : Nat) : Array String :=
  names.foldl (init := #[]) fun found name =>
    if name.kind != kind then found
    else if name.isMacintosh then #[name.text data] ++ found.filter (· != name.text data)
    else if name.platform != 0 && name.platform != 3 || found.contains (name.text data) then found
    else found.push (name.text data)

/-- Reads what a font says about itself, unless it has no name or no outlines. -/
def ofFace? (file : String) (number : Nat) (face : Face) : Option NamedFont := do
  guard face.hasOutlines
  let { data, .. } := face
  let names := namesOf face
  let ofKind := ofKind data names
  let orElse (names others : Array String) : Array String := if names.isEmpty then others else names
  let at? (name : String) (offset : Nat) : Nat := (face.table? (tag name)).elim 0 fun (start, _) => word16 data (start + offset)
  let selection := at? "OS/2" 62
  let macStyle := at? "head" 44
  let angle := (Float.ofInt face.measures.italicAngle) / 65536
  return {
    file, number, postScriptName := ← postScriptName? data names
    fullNames := ofKind 4, families := orElse (ofKind 16) (ofKind 1), styles := orElse (ofKind 17) (ofKind 2)
    weight := at? "OS/2" 4, width := at? "OS/2" 6
    slant := (1000 * Float.tan (-angle * 3.14159265358979323846 / 180)).toInt64.toInt
    isRegular := selection &&& 64 != 0
    isBold := (selection &&& 32) != 0 || macStyle &&& 1 != 0
    isItalic := selection &&& 1 != 0 || macStyle &&& 2 != 0
    sizes? := face.sizeRange? }

/-! ## Lists -/

/-- A line for a list of fonts. -/
def line (font : NamedFont) : String :=
  let sizes := font.sizes?.elim [] fun { designSize, family, smallest, largest } => [designSize, family, smallest, largest]
  let traits := (if font.isRegular then "r" else "") ++ (if font.isBold then "b" else "") ++ (if font.isItalic then "i" else "")
  let words (words : List String) : String := " ".intercalate words
  let names (names : Array String) : String := "|".intercalate names.toList
  "\t".intercalate [font.file, toString font.number, font.postScriptName, names font.fullNames, names font.families, names font.styles,
    words ([font.weight, font.width].map toString ++ [toString font.slant]), traits, words (sizes.map toString), font.package]

/-- Reads a line of a list. -/
def ofLine? (line : String) : Option NamedFont := do
  let [file, number, postScriptName, fullNames, families, styles, looks, traits, sizes, package] := line.splitOn "\t" | none
  let [weight, width, slant] := looks.splitOn " " | none
  let names (text : String) : Array String := (text.splitOn "|").toArray
  let sizes? := match (sizes.splitOn " ").filterMap (·.toNat?) with
    | [designSize, family, smallest, largest] => some { designSize, family, smallest, largest : SizeRange }
    | _ => none
  return {
    file, number := ← number.toNat?, postScriptName, fullNames := names fullNames, families := names families, styles := names styles
    weight := ← weight.toNat?, width := ← width.toNat?, slant := ← slant.toInt?, sizes?, package
    isRegular := traits.contains 'r', isBold := traits.contains 'b', isItalic := traits.contains 'i' }

/-- Files of TeX Live with a few characters of a font, but with the name of all of it. Packages don't load them by that name. -/
private def excerpts : List String := ["emo-lingchi.ttf"]

/-- Reads the names of all fonts in a file. -/
def ofFile (file : String) (data : ByteArray) : Array NamedFont :=
  if excerpts.contains file then #[] else
  (Array.range (Face.count data)).filterMap fun number => do ofFace? file number (← (Face.ofBytes data number).toOption)

end NamedFont

end Font.OpenType

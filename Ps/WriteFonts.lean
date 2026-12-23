import Pdf.Embed
import Pdf.WriteFont
import Ps.Machine

/-! Writing the fonts that a page shows text in. -/

namespace Ps

open Pdf (Object)
open Pdf.Write (BuildM add addObject differences putObject reserve)

namespace Write

/-- A CMap for the codes whose glyphs have a name that says what they are. -/
def toUnicode (named : Array (Nat × String)) : Option ByteArray := Id.run do
  let rows := named.filterMap fun (code, name) =>
    (Pdf.GlyphNames.toText? name).map fun text =>
      s!"<{((Pdf.Serialize.hexWord code).drop 2).toString}> <{Pdf.Serialize.utf16 text}>\n"
  if rows.isEmpty then return none
  let mut out := "/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def\n/CMapName /Adobe-Identity-UCS def\n/CMapType 2 def\n1 begincodespacerange\n<00> <FF>\nendcodespacerange\n"
  for group in [0:(rows.size + 99) / 100] do
    let rows := rows.extract (group * 100) ((group + 1) * 100)
    out := rows.foldl (· ++ ·) s!"{out}{rows.size} beginbfchar\n" ++ "endbfchar\n"
  return some (out ++ "endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n").toUTF8

/-- Adds the descriptor of a font, given what it says of the font's name and outlines. -/
def addDescriptor (known : Pdf.Dict) (box : Vector Pdf.Decimal 4) (stem : Pdf.Decimal) : BuildM Nat :=
  let edges := box.map Object.real
  addObject (.dict (known.merge ⟨#[("Flags", 4), ("FontBBox", .array edges.toArray), ("ItalicAngle", 0), ("Ascent", edges[3]),
    ("Descent", edges[1]), ("CapHeight", edges[3]), ("StemV", .real stem)]⟩))

def usualStem : Pdf.Decimal := .ofFloat 80 0

/-- Embeds the outlines of some glyphs. Returns the name of what is embedded, and the number of its descriptor. -/
def embedType1 (font : Font.Type1) (glyphs : Array String) : BuildM (String × Nat) := do
  let subset := (font.subset glyphs).toOption
  let (name, known) ← Pdf.Write.addType1 (subset.getD font) (subset.map fun _ => glyphs)
  return (name, ← addDescriptor known font.boundingBox (font.stemWidth.getD usualStem))

/-- The same for the glyphs of a TrueType font that some codes stand for. -/
def embedTrueType (name : String) (font : Pdf.TrueType) (codes : Array (Nat × Nat)) : BuildM (String × Nat) := do
  let data := (font.subset codes).toOption.getD font.data
  let name := s!"{Pdf.Write.subsetTag (codes.map toString)}+{name}"
  let file ← add (Pdf.Builder.deflated (Pdf.Serialize.items ⟨#[("Length1", (data.size : Nat))]⟩ .empty) data)
  let known : Pdf.Dict := ⟨#[("Type", .name "FontDescriptor"), ("FontName", .name name), ("FontFile2", .ref file 0)]⟩
  return (name, ← addDescriptor known (font.boundingBox.map fun edge => .ofFloat (1000 * edge) 0) usualStem)

end Write

/-- Adds the fonts of a page, and returns their numbers. The page's own objects have been added first, so they have the same numbers as there. -/
def addFonts (s : Machine) : BuildM (Array Nat) := do
  let { programs, fonts, .. } := s.page.resources
  let textOf (name : Name) : String := glyphText s.memory.names name
  let numbers ← fonts.mapM fun _ => reserve
  for { outlines, glyphs, .. } in programs, program in [0:programs.size] do
    /- For each font, its codes with what they show: the name of the glyph, and how that is used. -/
    let own := (fonts.zip numbers).filterMap fun (font, number) =>
      if font.program != program then none
      else some (number, font.codes.zipIdx.filterMap fun (glyph?, code) => glyph?.map fun glyph => (code, textOf glyph, glyphs.getD glyph {}))
    let embedded ← match outlines with
      | .type1 font => Write.embedType1 font ((Std.HashSet.ofArray (own.flatMap (·.2.map (·.2.1)))).toArray.qsort (· < ·))
      | _ => pure default
    for (number, shown) in own do
      let named : Array (Nat × String) := match outlines with
        | .drawn _ => shown.foldl (init := #[]) fun named (code, _, use) =>
          let name := textOf use.name
          let isTaken := name.isEmpty || name == ".notdef" || named.any (·.2 == name)
          named.push (code, if isTaken then s!"g{code}" else name)
        | _ => shown.map fun (code, name, _) => (code, name)
      let first := (shown[0]?.map (·.1)).getD 0
      let last := (shown.back?.map (·.1)).getD 0
      let widths := shown.foldl (init := Array.replicate (last + 1 - first) (0 : Object)) fun widths (code, _, { width, .. }) =>
        widths.set! (code - first) (Pdf.Embed.real (width * 1000 / outlines.unitsPerSize) 2)
      let encoding := ("Encoding", differences named)
      let details ← match outlines with
        | .standard name => pure #[("Subtype", .name "Type1"), ("BaseFont", .name name), encoding]
        | .type1 _ =>
          pure #[("Subtype", .name "Type1"), ("BaseFont", .name embedded.1), encoding, ("FontDescriptor", .ref embedded.2 0)]
        | .trueType name outlines =>
          let (name, descriptor) ← Write.embedTrueType name outlines (shown.map fun (code, _, { object, .. }) => (code, object))
          pure #[("Subtype", .name "TrueType"), ("BaseFont", .name name), ("FontDescriptor", .ref descriptor 0)]
        | .drawn _ =>
          let streams := (shown.zip named).map fun ((_, _, { object, .. }), (_, name)) => (name, Object.ref object 0)
          let real := Pdf.Embed.real 0.001
          pure #[("Subtype", .name "Type3"), encoding, ("FontBBox", .array #[0, 0, 0, 0]), ("FontMatrix", .array #[real, 0, 0, real, 0, 0]),
            ("CharProcs", .dict ⟨streams⟩), ("Resources", .ref 1 0)]
      /- Viewers know what the names of glyphs mean in an encoding, but look no further for these fonts. -/
      let map ← match outlines, Write.toUnicode named with
        | .drawn _, some map | .trueType .., some map => pure #[("ToUnicode", .ref (← add (Pdf.Builder.deflated .empty map)) 0)]
        | _, _ => pure #[]
      let entries : Array (String × Object) := #[("Type", .name "Font"), ("FirstChar", first), ("LastChar", last), ("Widths", .array widths)]
      putObject number (.dict ⟨entries ++ details ++ map⟩)
  return numbers

end Ps

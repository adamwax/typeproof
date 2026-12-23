import Pdf.Embed
import Pdf.Face
import Pdf.WriteFont

/-!
# Fonts of included pages

Figures made with TeX have the same fonts as the document around them, each with outlines for just the letters that it shows. A Type 1
font takes some kilobytes before its first letter, so a PDF with many figures gets much smaller if they share their outlines with
each other and with the document. In pdfTeX the installed font of the same name takes the place of theirs. That can be another
version, with other outlines, so here fonts share only what is the same.
-/

namespace Pdf

open Embed (Importer ImportM)
open Font (Type1)
open Write

namespace IncludedFonts

/-- A font of an included page. -/
structure Part where
  font : Embed.IncludedFont
  file : File
  /-- Where its outlines are from: which of the files, and which object in it. -/
  source : Nat × Nat
  outlines : Type1
  digest : UInt64

/-- Fonts that have the same outlines, as far as each of them has a letter at all. -/
structure Family where
  /-- The outlines of all of them. -/
  whole : Type1
  /-- The glyphs of `whole` by their names. -/
  glyphs : Std.HashMap String ByteArray
  digest : UInt64
  /-- The key of the document's own font among them, which has every outline that the others have. -/
  key? : Option String := none
  parts : Array Part := #[]

/-- Stands for all that decides how a font looks, except for its glyphs and subroutines: its matrix, and the words of its private
part, whatever there is between them. -/
def digest (font : Type1) : UInt64 :=
  font.privateText.foldl (init := hash (font.matrix.toList.map Font.PostScript.showNumber)) fun digest piece =>
    if let .text text := piece then words text digest else digest
where
  words (text : ByteArray) (digest : UInt64) : UInt64 := Id.run do
    let mut digest := digest
    let mut position := 0
    repeat
      let some { start, stop, .. } := Font.PostScript.token? text position | break
      digest := mixHash digest (hash (text.extract start stop))
      position := stop
    return digest

namespace Family

def ofFont (font : Type1) (digest : UInt64) : Family :=
  { whole := font, glyphs := .ofList font.glyphs.toList, digest }

/-- Adds a font, unless it has a glyph or a subroutine that is different in the others. A subset has a subroutine that only returns
in place of each one that it leaves out. The first font that has a glyph for a code decides on it. -/
def add? (family : Family) (part : Part) : Option Family := do
  let { whole, glyphs, .. } := family
  let { outlines, .. } := part
  guard (whole.name == outlines.name && family.digest == part.digest)
  let new ← outlines.glyphs.filterMapM fun (name, charstring) =>
    match glyphs[name]? with
    | none => some (some (name, charstring))
    | some known => if known == charstring then some none else none
  let isLeftOut (subr : ByteArray) := subr.size < 2
  let subrs ← (Array.range (max whole.subrs.size outlines.subrs.size)).mapM fun number =>
    let known := whole.subrs.getD number .empty
    let subr := outlines.subrs.getD number .empty
    if isLeftOut subr || subr == known then some known else if isLeftOut known then some subr else none
  guard (family.key?.isNone || new.isEmpty && subrs == whole.subrs)
  return { family with
    whole := { whole with
      glyphs := whole.glyphs ++ new, subrs
      encoding := whole.encoding.zipWith (fun known new => if known.isEmpty || known == ".notdef" then new else known) outlines.encoding }
    glyphs := glyphs.insertMany new
    parts := family.parts.push part }

/-- Whether the PDF gets smaller by this. -/
def isShared (family : Family) : Bool :=
  if family.key?.isSome then !family.parts.isEmpty
  else family.parts.any fun part => some part.source != family.parts[0]?.map (·.source)

/-- Puts the outlines into the PDF if the document has no such font itself. The first font describes them. -/
def addOutlines (family : Family) : BuildM Outlines := do
  let (name, known) ← addType1 family.whole (some (family.whole.glyphs.map (·.1)))
  let entries := (family.parts[0]?.map fun { file, font, .. } =>
    (file.getDict font.dict "FontDescriptor").entries.filterMap fun (key, value) =>
      match file.resolve value with
      | .stream .. | .dict _ | .null => none
      | .array items => some (key, .array (items.map file.resolve))
      | value => some (key, value)).getD #[]
  return { name, descriptor := ← addObject (.dict (known.merge ⟨entries⟩)) }

end Family

/-- Finds out which fonts of included pages share their outlines, with each other or with `own` fonts of the document. -/
def families (own : Array Font.Loaded) (importers : Array Importer) : Array Family := Id.run do
  let name (file : File) (font : Embed.IncludedFont) : String := Face.untagged ((file.get font.dict "BaseFont").toName?.getD "")
  let mut sources : Std.HashMap String (Std.HashSet (Nat × Nat)) := {}
  for importer in importers, index in [0:importers.size] do
    for font in importer.fonts do
      sources := sources.alter (name importer.file font) fun known => some ((known.getD {}).insert (index, font.outlines))
  let mut families : Array Family := #[]
  for font in own do
    if let .type1 program := font.program then
      let key := outlinesKey font
      if sources.contains program.name && !families.any (·.key? == some key) then
        families := families.push { Family.ofFont program (digest program) with key? := some key }
  for importer in importers, index in [0:importers.size] do
    let { file, .. } := importer
    for font in importer.fonts do
      let name := name file font
      let isAlone := (sources.getD name {}).size < 2 && !families.any (·.whole.name == name)
      if isAlone then continue
      let some outlines := (Type1.parse (file.streamData (.ref font.outlines 0))).toOption | continue
      let part : Part := { font, file, source := (index, font.outlines), outlines := { outlines with name }, digest := digest outlines }
      let joined? := (Array.range families.size).findSome? fun place => do return (place, ← (← families[place]?).add? part)
      families := match joined? with
        | some (place, family) => families.set! place family
        | none => families.push { Family.ofFont part.outlines part.digest with parts := #[part] }
  return families.filter (·.isShared)

/-- What the dictionary of a font has once it shares outlines that are called `name`. A name that the font has no glyph for stays
without one. As in pdfTeX, a code without a name stands for what it does in the outlines: Matplotlib 3.11.0 has no name for code 0,
which is the minus sign in CMSY10. -/
def Part.entries (part : Part) (name : String) : Dict :=
  let { font, file, outlines, .. } := part
  let encoding := Face.readEncoding file font.dict (some outlines.encoding) true
  let named := ((Array.range 256).zip encoding).filterMap fun (code, glyph) =>
    if glyph.isEmpty then none else some (code, if (outlines.charstring? glyph).isSome then glyph else ".notdef")
  let kept := font.dict.entries.filter fun (key, _) => !["BaseFont", "FontDescriptor", "Encoding"].contains key
  ⟨kept ++ #[("BaseFont", .name name), ("Encoding", differences named)]⟩

/-- Puts the outlines of all fonts into the PDF, and then the Type 1 fonts of included pages, which waited for that. `own` has the
fonts of the document with the codes that it uses. Returns their outlines by their keys. -/
def put (own : Array (Font.Loaded × Array Nat)) (importers : Array Importer) : BuildM (Std.HashMap String Outlines) := do
  let families := families (own.map (·.1)) importers
  let more : Std.HashMap String (Array String) := families.foldl (init := {}) fun more { key?, parts, .. } =>
    key?.elim more fun key => more.insert key (parts.flatMap fun part => part.outlines.glyphs.map (·.1))
  let outlines ← addAllOutlines own more
  let mut shared : Std.HashMap Nat (Dict × Nat) := {}
  for family in families do
    let { name, descriptor, .. } ← match family.key? with
      | some key => pure (outlines.getD key default)
      | none => family.addOutlines
    for part in family.parts do
      shared := shared.insert part.font.number (part.entries name, descriptor)
  for importer in importers do
    let copy : ImportM Unit := importer.fonts.forM fun { number, dict, .. } => do
      let (dict, entries) := match shared[number]? with
        | some (dict, descriptor) => (dict, #[("FontDescriptor", Object.ref descriptor 0)])
        | none => (dict, #[])
      putObject number (.dict ((← Importer.renumber (.dict dict)).toDict.merge ⟨entries⟩))
      Importer.finish
    discard (copy.run importer)
  return outlines

end IncludedFonts

end Pdf

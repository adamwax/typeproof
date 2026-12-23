import Font.Encoding
import Font.Map
import Font.Tfm.Metrics
import Font.Type1.Subset
import Pdf.TrueType
import Tex.Files
import Tex.Page

/-! Finds the outlines of the fonts that a TeX document uses. -/

namespace Font

open Pdf (Encoding)

/-- The outlines of a font, by the kind of file that they come in. -/
inductive Program where
  | type1 (font : Type1)
  /-- These can also be an OpenType font with a compact font in it. -/
  | trueType (font : Pdf.TrueType)

namespace Program

def parse (data : ByteArray) : Except String Program :=
  if Pdf.TrueType.isFont data then .trueType <$> Pdf.TrueType.ofBytes data else .type1 <$> Type1.parse data

/-- The glyph that each character code selects without an encoding file, as far as a glyph has a name. -/
def encoding : Program → Encoding
  | .type1 font => font.encoding
  | .trueType font => font.compact.elim (.replicate 256 "") fun compact =>
    compact.encoding.map fun glyph => if glyph == 0 then "" else compact.names.getD glyph ""

end Program

/-- What drawing with a TeX font takes. -/
structure Loaded where
  entry : MapEntry
  /-- The glyph that each character code selects. -/
  encoding : Encoding
  /-- All glyphs of the font, slanted and stretched as `entry` says. -/
  program : Program
  metrics : Metrics

/-- Does the same as `read`, but only once for each name. -/
def remember {α : Type} (read : String → IO α) : IO (String → IO α) := do
  let known ← IO.mkRef ({} : Std.HashMap String α)
  return fun name => do
    if let some found := (← known.get)[name]? then return found
    let found ← read name
    known.modify (·.insert name found)
    return found

namespace FontMap

/-- Splits the argument of `\pdfmapfile` or `\pdfmapline` into its modifier and the rest. -/
private def splitModifier (argument : String) : Option Mode × String :=
  match argument.toList with
  | '+' :: rest => (some .addMissing, .ofList rest)
  | '=' :: rest => (some .replace, .ofList rest)
  | '-' :: rest => (some .remove, .ofList rest)
  | _ => (none, argument)

/-- What the font maps say about the fonts of a document: every `pdftex.map` there is, as the document's changes leave
them. A first change without a modifier keeps them out. The font for hidden spaces is known without a map, as in pdfTeX.
The answer also has complaints about what cannot be read. -/
def load (files : Tex.FileAccess) (changes : Array Tex.PdfTex.FontMapChange) (fonts : Array String) :
    IO (FontMap × Array String) := do
  let fonts := Std.HashSet.ofArray (fonts.map String.toUTF8)
  let hasModifier : Tex.PdfTex.FontMapChange → Bool
    | .file argument | .line argument => (splitModifier argument).1.isSome
  let changes := if changes[0]?.all hasModifier then #[.file "+pdftex.map"] ++ changes else changes
  let mut map : FontMap := {}
  if fonts.contains "pdftexspace".toUTF8 then
    map := map.insert "pdftexspace"
      { name := "pdftexspace", postScriptName := some "PdfTeX-Space", fontFile := some "pdftexspace.pfb" }
  let subfonts? ← remember fun name => return (← files.read name).map Subfonts.parse
  let mut complaints := #[]
  for change in changes do
    let (mode, texts) ← match change with
      | .line argument =>
        let (mode, line) := splitModifier argument
        pure (mode, #[line.toUTF8])
      | .file argument =>
        let (mode, name) := splitModifier argument
        let found ← if name.isEmpty then pure #[] else files.readAll name
        if found.isEmpty && !name.isEmpty then
          complaints := complaints.push s!"there is no font map {name}"
        pure (mode, found)
    for text in texts do
      let (changed, more) ← map.read (mode.getD .addMissing) fonts subfonts? text
      map := changed
      complaints := complaints ++ more
  return (map, complaints)

/-- What `parse` makes of a file, if there is such a file. -/
def readFile {α : Type} (files : Tex.FileAccess) (parse : ByteArray → Except String α) (file : String) : IO (Option (Except String α)) :=
  return (← files.read file).map parse

/-- Finds the metrics, the outlines, and the encoding of a TeX font. Fonts can have their outlines in the same file, so a
`program?` that remembers the files it has read serves many of them. -/
def openFont (map : FontMap) (files : Tex.FileAccess) (name : String)
    (program? : String → IO (Option (Except String Program)) := readFile files Program.parse) : ExceptT String IO Loaded := do
  let need {α : Type} (file : String) (find : String → IO (Option (Except String α))) : ExceptT String IO α := do
    let some found ← find file | throw s!"there is no file {file}, which {name} needs"
    found.mapError (s!"{name} cannot use {file}: {·}")
  let some entry := map[name]? | throw s!"the font map has no entry for {name}"
  let some fontFile := entry.fontFile | throw s!"the font map has no font file for {name}"
  let program ← need fontFile program?
  let encoding ← match entry.characters, entry.encodingFile with
    | some characters, _ => pure (Subfonts.encoding characters)
    | none, some file => need file (readFile files parseEncoding)
    | none, none => pure program.encoding
  let metrics ← need s!"{name}.tfm" (readFile files Metrics.parse)
  let program ← match program with
    | .type1 font => pure (.type1 (font.reshape entry.slant entry.extend))
    | .trueType _ =>
      if entry.slant.mantissa != 0 || entry.extend.toFloat != 1 then
        throw s!"{name} cannot have {fontFile} slanted or stretched, because that takes a Type 1 font"
      pure program
  return { entry, encoding, metrics, program }

end FontMap

end Font

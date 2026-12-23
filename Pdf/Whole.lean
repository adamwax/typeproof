import Pdf.Content
import Pdf.Embed
import Pdf.WriteFont

/-!
# Taking things from the last whole PDF

While someone types, the browser has the last whole PDF, and gets a small one with each letter for the page that it is on. A picture has to
look there as it does in the whole one, although it can lack glyphs that only show because the document has them. So the page takes its
pictures from there. If the browser can put data from the whole PDF into its place, the page takes fonts as well, and only names the data
of all that.
-/

namespace Pdf

open Embed (ImportM Importer)

/-- A PDF that others can take fonts and pictures from. -/
structure Whole where
  file : Thunk File := .pure { objects := {}, trailer := {} }
  /-- The object of each font, by what tells it from others, and the codes that it has glyphs for. -/
  fonts : Std.HashMap String (Nat × Array Nat) := {}
  /-- The fonts of words, by what tells their outlines apart. -/
  wordFonts : Std.HashMap (String × Nat × Bool) Content.WordFace := {}
  /-- The object of each picture, and what it takes to draw it. -/
  pictures : Std.HashMap String (Nat × Content.Drawable) := {}
  /-- Whether others only name the data of what they take. -/
  isNaming : Bool := false
deriving Inhabited

namespace Whole

/-- What tells a font from others. One without outlines is for a single size, and has that in its name only if the document had it in
another size before. -/
def keyOf (font : Tex.FontUse) (source? : Option FontSource) : String :=
  let sized := s!" at {font.size}"
  if source? matches some (.bitmaps _) && !font.name.endsWith sized then font.name ++ sized else font.name

/-- What tells the outlines of a font for words from others. -/
def keyOfWords (font : Tex.WordFont) : String × Nat × Bool := (font.file, font.number, font.options.isVertical)

/-- What tells a picture from others, unless its file is another one now that is just as long. -/
def nameOf (picture : Tex.PdfTex.Image) : String :=
  let page := match picture.page with
    | .number number => toString number
    | .name name => s!"({Syntax.latin1 name})"
  s!"{picture.file} {picture.data.size} {page} {repr picture.box} {Syntax.latin1 picture.attributes}"

variable (whole : Whole)

/-- Takes the font with a key if it has a glyph for each code. Returns the number that it has from now on. -/
def takeFont? (key : String) (codes : Array Nat) : ImportM (Option Nat) := do
  let some (object, known) := if whole.isNaming then whole.fonts[key]? else none | return none
  if codes.all known.contains then return some (← Importer.number object) else return none

/-- Takes a font for words if it has all of these glyphs. -/
def takeWordFont? (font : Tex.WordFont) (glyphs : Array Nat) : ImportM (Option Content.WordFace) := do
  let some face := if whole.isNaming then whole.wordFonts[keyOfWords font]? else none | return none
  if glyphs.all face.widths.contains then return some { face with object := ← Importer.number face.object } else return none

/-- Takes a picture, and gives it the number that macros know it by. -/
def takePicture? (picture : Tex.PdfTex.Image) : ImportM (Option Content.Drawable) := do
  let some (object, drawable) := whole.pictures[nameOf picture]? | return none
  modify fun importer => { importer with
    numbers := importer.numbers.insert object picture.object, pending := (object, picture.object) :: importer.pending }
  let group ← match drawable.group with
    | .page group => Content.Group.page <$> Importer.renumber group
    | group => pure group
  return some { drawable with name := s!"Im{picture.object}", group }

/-- Copies all that was taken, with everything that it refers to. If the data only gets a name, a stream has `/Same` with a number in its
place, which is its `hash`. -/
partial def copy : ImportM Unit := do
  let { file, pending, .. } ← get
  let (old, new) :: pending := pending | return
  modify ({ · with pending })
  match ← Importer.body (file.object old), whole.isNaming with
  | .stream entries data, true => Write.put new (.stream (Serialize.text s!" /Same {hash data}" entries) .empty)
  | body, _ => Write.put new body
  copy

end Whole

end Pdf

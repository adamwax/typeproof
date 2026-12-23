import Pdf.WriteFont

/-! Spaces that don't show, for programs that read the text of a PDF. Without them it has none, since TeX only moves on to
where the next word starts. -/

namespace Pdf.HiddenSpaces

open Tex (Document Mark Page Scaled)

/-- What there is to know of a font. -/
structure Face where
  /-- How far each code moves the pen. -/
  widths : Array Scaled
  shortGap? : Option Scaled
  hasSpace : Bool
  /-- The font for spaces after its letters, as wide or narrow as they are, before letters of a font without a space. -/
  spaces : Nat
deriving Inhabited

structure State where
  marks : Array Mark
  isOn : Bool := false
  /-- The font of the last glyph and where it ends, as long as only text has followed it. -/
  last? : Option (Nat × Scaled × Scaled) := none

/-- Adds a glyph, and moves to its end. -/
def State.set (faces : Array Face) (font : Nat) (code : UInt8) (x y : Scaled) (state : State) : State :=
  let width := (faces.getD font default).widths.getD code.toNat 0
  { state with marks := state.marks.push (.glyph font code x y), last? := some (font, x + width, y) }

/-- Adds a mark, with a space before it if it starts a word. Spaces that a document sets itself come from `fallback`. -/
def State.add (faces : Array Face) (fallback : Nat) (state : State) (mark : Mark) : State :=
  match mark with
  | .hiddenSpaces isOn => { state with isOn }
  | .hiddenSpace x y => state.set faces fallback 32 x y
  | .glyph font code x y =>
    let { shortGap?, hasSpace, .. } := faces.getD font default
    let shortGap? := (state.last?.bind fun (last, _) => (faces.getD last default).shortGap?).merge min shortGap?
    let state := match state.last?, shortGap? with
      | some (last, stop, line), some shortGap =>
        if state.isOn && line == y && x - stop > shortGap then
          state.set faces (if hasSpace then font else (faces.getD last default).spaces) 32 stop y
        else state
      | _, _ => state
    state.set faces font code x y
  | mark =>
    let isInText := mark.asLiteral matches .directLiteral _ | .special .. | .source ..
    { state with marks := state.marks.push mark, last? := if isInText then state.last? else none }

/-- Whether a page asks for hidden spaces. -/
def isAsking (page : Page) : Bool :=
  page.marks.any fun mark => mark matches .hiddenSpace .. | .hiddenSpaces true

/-- Whether a font has a space of its own. As in pdfTeX, only one with an encoding file can. -/
def hasSpace : FontSource → Bool
  | .found font => font.entry.encodingFile.isSome && font.encoding[32]? == some "space"
  | _ => false

/-- The size in which each font first comes up on the pages. As in pdfTeX, its other sizes don't use its space, and neither
does this one when it is stretched. -/
def firstSizes (fonts : Array Tex.FontUse) (pages : Array Page) : Std.HashMap String Scaled := Id.run do
  let mut sizes := {}
  for page in pages do
    for mark in page.marks do
      if let .glyph font .. := mark then
        let { name, size, .. } := fonts.getD font default
        sizes := sizes.insertIfNew name size
  return sizes

/-- Puts glyphs for the hidden spaces that a document asks for on its pages. `sources` has its fonts by name. -/
def fill (document : Document) (sources : Std.HashMap String FontSource) : Document :=
  let { fonts, pages, extras, .. } := document
  if !pages.any isAsking && !extras.forms.any (isAsking ·.page) then document
  else
    let fallback := fonts.size
    let expansions := fonts.foldl (init := #[0]) fun found { expansion, .. } =>
      if found.contains expansion then found else found.push expansion
    let fonts := fonts ++ expansions.map ({ name := extras.spaceFont, size := 10 * 65536, expansion := · })
    let firstSizes := firstSizes fonts pages
    let faces := fonts.map fun { name, size, expansion, shortGap?, .. } =>
      let source? := sources[name]?
      let width (character : Option Font.CharMetrics) : Scaled :=
        character.elim 0 fun character => character.width * size * (1000 + expansion) / (1000 * 2 ^ 20)
      { widths := source?.elim #[] fun source => source.metrics.characters.map width
        shortGap?, hasSpace := expansion == 0 && firstSizes[name]? == some size && source?.any hasSpace
        spaces := fallback + (expansions.idxOf? expansion).getD 0 }
    let fill (page : Page) : Page :=
      let { marks, .. } := (Tex.spreadSources page.marks).foldl (init := { marks := #[] }) (State.add faces fallback)
      { page with marks := Tex.gatherSources marks }
    { document with
      fonts, pages := pages.map fill
      extras := { extras with forms := extras.forms.map fun form => { form with page := fill form.page } } }

end Pdf.HiddenSpaces

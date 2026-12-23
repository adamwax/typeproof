import Tex.Engine.Rest

/-!
# Notes about pages

A process that stays shows a page with new text at once. So it notes for each page what it looks like, from which lines it shows
something, and what is left to do when it is done.
-/

namespace Tex.Engine

/-! ## What a page looks like -/

/-- What some marks need, each once: fonts, the fonts of words, images and forms. -/
private structure Needs where
  fonts : Array Nat := #[]
  wordFonts : Array Nat := #[]
  images : Array Nat := #[]
  forms : Array Nat := #[]

private def Needs.add (needs : Needs) : Mark → Needs
  | .glyph font .. => if needs.fonts.contains font then needs else { needs with fonts := needs.fonts.push font }
  | .word font .. => if needs.wordFonts.contains font then needs else { needs with wordFonts := needs.wordFonts.push font }
  | .image object .. => if needs.images.contains object then needs else { needs with images := needs.images.push object }
  | .form object .. => if needs.forms.contains object then needs else { needs with forms := needs.forms.push object }
  | _ => needs

/-- A number for what some marks show. It is the same wherever they were read, and whatever numbers their fonts and objects have. Forms
can be in each other, up to so many levels. -/
private def lookOf : (depth : Nat) → Array Mark → TexM UInt64
  | 0, _ => return 0
  | depth + 1, marks => do
    let needs := marks.foldl Needs.add {}
    let { extras, .. } ← pdfState
    let usedFonts := (← xeTeXState).usedFonts
    let mut fonts : Array UInt64 := .replicate ((← fontPtr.get).toNatClampNeg + 1) 0
    for font in needs.fonts do fonts := fonts.set! font (← lookOfFont (Int32.ofNat font))
    let mut wordFonts : Array UInt64 := .replicate usedFonts.size 0
    for font in needs.wordFonts do wordFonts := wordFonts.set! font (← lookOfFont usedFonts[font]!)
    let mut drawings : Std.HashMap Nat UInt64 := {}
    for object in needs.images do
      let some { file, data, .. } := extras.images.find? (·.object == object) | continue
      drawings := drawings.insert object (mix (mix 2 file) data.size)
    for object in needs.forms do
      let some { page, .. } := extras.forms.find? (·.object == object) | continue
      drawings := drawings.insert object (← lookOf depth page.marks)
    return marks.foldl (init := (0 : UInt64)) fun look mark => match mark with
      | .glyph font code x y => mix (mix (mixHash (mixHash look fonts[font]!) code.toUInt64) x) y
      | .word font x y { glyphs, .. } =>
        glyphs.foldl (init := mix (mix (mixHash look wordFonts[font]!) x) y) fun look { id, x, y, .. } => mix (mix (mixHash look id.toUInt64) x) y
      | .rule x y width height => mix (mix (mix (mix look x) y) width) height
      | .literal x y content | .special x y content => mix (mix (mix look x) y) content
      | .pageLiteral content | .directLiteral content => mix look content
      | .image object x y width height => mix (mix (mix (mix (mixHash look (drawings.getD object 0)) x) y) width) height
      | .form object x y => mix (mix (mixHash look (drawings.getD object 0)) x) y
      | .hiddenSpace .. | .hiddenSpaces _ | .source .. => look

/-! ## Where it was read -/

/-- The lines that some marks were read in. -/
private structure Reading where
  /-- The last line. -/
  file : Nat := 0
  line : Nat := 0
  /-- Whether there is no more to note about it. -/
  isNoted : Bool := true
  lines : Array PageLine := #[]

/-- The lines that a page shows something from, in the order in which it does. What has the place that the job is at does not count, because the
number of the page and everything else without a place of its own has it, too. -/
private def linesOf (sources : Array SourceFile) (current : SourceByte) (marks : Array Mark) : Array PageLine :=
  let reading := marks.foldl (init := ({} : Reading)) fun reading mark => match mark with
    | .source file line column =>
      let line := if file == current.file && line == current.line && column == current.column then 0 else line
      if file == reading.file && line == reading.line then reading else { reading with file, line, isNoted := line == 0 }
    | .glyph .. | .word .. | .image .. | .form .. | .rule .. | .special .. =>
      if reading.isNoted then reading else
        let { file := path, version, lines := starts, .. } := sources[reading.file]!
        { reading with isNoted := true, lines := reading.lines.push { file := path, version, start := starts[reading.line - 1]! } }
    | _ => reading
  reading.lines

/-- The lines of classes and packages that a page shows something from, given where it says that it was read. -/
private def packageLinesOf (sources : Array SourceFile) (packagePlaces : Std.HashMap SourcePlace (Std.HashSet SourcePlace)) (marks : Array Mark) :
    Array PageLine := Id.run do
  if packagePlaces.isEmpty then return #[]
  let mut seen : Std.HashSet SourcePlace := {}
  let mut lines := #[]
  for mark in marks do
    let .source file line column := mark | continue
    if line == 0 then continue
    let place := sources[file]!.placeOf line column
    let some origins := packagePlaces[place]? | continue
    if seen.contains place then continue
    seen := seen.insert place
    for origin in origins do
      let { file, line, .. } := origin.byte sources
      if line == 0 then continue
      let { file := path, version, lines := starts, .. } := sources[file]!
      let found : PageLine := { file := path, version, start := starts[line - 1]! }
      if !lines.contains found then lines := lines.push found
  return lines

/-- Notes what a process that stays wants to know about the page that is done now. -/
def notePage : Proc Unit := proc do
  let { knowledge?, pages, pageNotes, sources, packagePlaces, inputFile, readFile, .. } ← env
  let some knowledge := knowledge? | return
  let pages ← pages.get
  let some { marks, .. } := pages.back? | return
  let notes ← pageNotes.get
  if notes.size == pages.size then return
  let sources ← sources.get
  let current ← curSource.get
  let rest : Rest := {
    look := ← lookOfRest, files := ← openFiles ((← inputFile.get) ++ (← readFile.get))
    readings := (← knowledge.dealings.get).readings.size }
  let lines := linesOf sources (if current > 0 then SourcePlace.byte current sources else {}) marks
  pageNotes.modify (·.push {
    look := ← lookOf 20 marks, lines := lines ++ packageLinesOf sources (← packagePlaces.get) marks
    before := notes.back?.elim {} (·.after), after := rest })

end Tex.Engine

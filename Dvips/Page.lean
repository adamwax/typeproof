import Dvips.Files
import Dvips.Fonts
import Pdf.Measure
import Ps.Document
import Ps.Write

/-!
# Pages

Letters and rules go straight into the PDF. PostScript only runs for what stands around a page, and for its `\special`s. What it paints between
two letters becomes a picture there. What it does to the coordinates, to the clipping path and to the colour counts for the letters after it.
So it need not run again if only the letters change.

Some letters are only PostScript's: those in a procedure that one `\special` opens and another one closes, those that a document wants to show in
its own way, and those in a colour or a picture that letters in the PDF cannot have. They become a part of the program.
-/

namespace Dvips

open Pdf (Matrix)
open Ps (pageUnit)
open Tex (Mark Scaled)

/-! ## Colours -/

/-- The colours in effect, as PostScript. They go on from page to page. -/
structure Colors where
  usual : ByteArray := "Black".toUTF8
  /-- What `color push` has set, the last one first. -/
  pushed : List ByteArray := []
  background? : Option ByteArray := none
deriving BEq, Hashable, Inhabited

namespace Colors

def now (colors : Colors) : ByteArray := colors.pushed.headD colors.usual

/-- The colours after a `\special`, if it changes them. -/
def after? (colors : Colors) : Special → Option Colors
  | .background color => some { colors with background? := some color }
  | .setColor color => some { colors with usual := color, pushed := [] }
  | .pushColor color => some { colors with pushed := color :: colors.pushed }
  | .popColor => some { colors with pushed := colors.pushed.tail }
  | _ => none

/-- The colours that some `\special`s leave. -/
def after (colors : Colors) (specials : Array Special) : Colors :=
  specials.foldl (init := colors) fun colors special => (colors.after? special).getD colors

end Colors

/-! ## A page before and after -/

/-- What all pages of a document have in common. -/
structure Script where
  files : Files
  fonts : Fonts
  width : Scaled
  height : Scaled
  /-- How much `\mag` enlarges the document, in thousandths. -/
  magnification : Nat
  /-- The state that the prologue has left, and a number for what that was. -/
  prologue : Ps.Machine
  key : UInt64

/-- A `\special` on a page. -/
structure Placed where
  special : Special
  x : Scaled
  y : Scaled
  /-- Where it was read. -/
  source? : Option Mark

/-- A page as its `\special`s divide it. -/
structure Layout where
  /-- How many pages come before it, and the colours that they leave. -/
  number : Nat
  colors : Colors
  specials : Array Placed := #[]
  /-- The letters and rules before the first of them, and those after each one. The place in the source comes before each letter. -/
  stretches : Array (Array Mark) := #[#[]]
  /-- A number for everything that its programs depend on, apart from the letters themselves. -/
  key : UInt64

namespace Layout

def ofMarks (script : Script) (marks : Array Mark) (number : Nat) (colors : Colors) : Layout :=
  let empty : Layout := { number, colors, key := hash (script.key, number, colors) }
  ((Tex.spreadSources marks).foldl (init := (empty, none)) fun (layout, source?) mark => match mark with
    | .source .. => (layout, some mark)
    | .special x y text =>
      let special := Special.parse text
      let isAfterLetters := layout.stretches.back?.any (!·.isEmpty)
      ({ layout with
        specials := layout.specials.push { special, x, y, source? }, stretches := layout.stretches.push #[]
        key := hash (layout.key, isAfterLetters, text, x, y, special.file?.map script.files.content) }, none)
    | mark => ({ layout with stretches := layout.stretches.modify (layout.stretches.size - 1) fun stretch =>
      (source?.elim stretch stretch.push).push mark }, none)).1

/-- The colours that it leaves to the next page. -/
def colorsAfter (layout : Layout) : Colors := layout.colors.after (layout.specials.map (·.special))

/-- Pages that follow each other. So many others and their `colors` come before them. -/
def ofPages (script : Script) (pages : Array Tex.Page) (number : Nat) (colors : Colors) : Array Layout :=
  pages.foldl (init := #[]) fun layouts page =>
    layouts.push (.ofMarks script page.marks (number + layouts.size) (layouts.back?.elim colors colorsAfter))

/-- A number for the letters and rules, whatever numbers their fonts have. -/
def letters (layout : Layout) (fonts : Fonts) : UInt64 :=
  layout.stretches.foldl (init := 0) fun key stretch => stretch.foldl (init := hash (key, stretch.size)) fun key mark => match mark with
    | .glyph font code x y =>
      let { name, size, .. } := fonts.uses.getD font default
      hash (key, name, size, code, x, y)
    | .rule x y width height => hash (key, x, y, width, height)
    | _ => key

end Layout

/-- Something that goes into the PDF. -/
inductive Piece where
  /-- A stretch of the page, by its place in the layout. -/
  | stretch (index : Nat)
  /-- Operators for how everything after them looks. -/
  | look (operators : ByteArray)
  /-- A picture with its lower left corner at a place. The `\special` with this place in the layout has begun it. An image without a file
  is a page of `Printed.drawings`. -/
  | picture (image : Tex.PdfTex.Image) (x y width height : Scaled) (special : Nat)

/-- What the programs of a page come to. -/
structure Printed where
  pieces : Array Piece := #[]
  /-- A PDF with a page for each part that they have painted without a break. -/
  drawings : ByteArray := .empty
  /-- A number for the letters of the page, if programs have shown some of them. -/
  letters? : Option UInt64 := none
  /-- What they have told the PDF. -/
  notes : Array Ps.Note := #[]
  /-- What went wrong. -/
  complaint? : Option String := none
deriving Inhabited

namespace Printed

/-- About how many bytes it takes. -/
def size (printed : Printed) : Nat :=
  printed.pieces.foldl (init := printed.drawings.size + 400 * printed.notes.size) fun size piece => size + match piece with
    | .stretch _ => 0
    | .look operators => operators.size
    | .picture image .. => image.data.size

/-- The page with all of that, and the images on it. Their numbers come after `last`. -/
def fill (printed : Printed) (layout : Layout) (last : Nat) : Array Mark × Array Tex.PdfTex.Image :=
  let file := s!"{hash printed.drawings}.pdf"
  let (marks, images) := printed.pieces.foldl (init := (#[], #[])) fun (marks, images) piece => match piece with
    | .stretch index => (marks ++ layout.stretches.getD index #[], images)
    | .look operators => (marks.push (.pageLiteral operators), images)
    | .picture image x y width height special =>
      let object := last + images.size + 1
      let image := if image.file.isEmpty then { image with file, data := printed.drawings } else image
      let source? := layout.specials[special]?.bind (·.source?)
      ((source?.elim marks marks.push).push (.image object x y width height), images.push { image with object })
  (Tex.gatherSources marks, images)

end Printed

/-! ## Between programs -/

/-- What letters look like. -/
private structure Look where
  /-- What has become of the coordinates of the page, in points. -/
  matrix : Matrix := {}
  clip : Ps.Clip := []
  paint : Ps.Paint := .gray 0

namespace Look

private def isLike (look other : Look) : Bool :=
  let isNear (part : Matrix → Float) (within : Float) : Bool := (part look.matrix - part other.matrix).abs < within
  [(·.a), (·.b), (·.c), (·.d)].all (isNear · 1e-6) && [(·.e), (·.f)].all (isNear · 5e-4) &&
    look.clip.map (·.id) == other.clip.map (·.id) && look.paint == other.paint

/-- Operators for the usual look that make what follows look this way. -/
private def operators (look : Look) : ByteArray :=
  let toPoints : Matrix := .scale (1 / pageUnit) (1 / pageUnit)
  let canvas : Ps.Canvas := { out := "q\n".toUTF8 }
  let canvas := look.clip.foldr (init := canvas) fun step canvas => canvas.addClip { step with path := step.path.transform toPoints }
  (canvas.matrix look.matrix |>.write "cm\n" |>.setPaint look.paint true |>.setPaint look.paint false).out

end Look

/-- What does not change on a page. -/
private structure Setting where
  script : Script
  layout : Layout
  /-- Leads from the coordinates of the page, in points, to those that TeX's places are in. -/
  toTeX : Matrix
  /-- What the names of some commands stand for. -/
  commands : Array (Option Nat)

private structure State where
  pieces : Array Piece := #[]
  parts : Array Ps.Part := #[]
  /-- How the last piece looks. -/
  look : Look := {}
  /-- Whether the next letter looks the same, because no program has run since. -/
  isReady : Bool := false
  /-- PostScript that waits for more: a procedure that is not complete yet, or letters. -/
  code : ByteArray := .empty
  /-- Where programs have moved last, in pixels, unless something else can have moved since. -/
  here? : Option (Int × Int) := none
  /-- Whether programs know the fonts of the page, because they show some letters. -/
  hasFonts : Bool := false
  drawing : Drawing := {}
  colors : Colors
  /-- The `\special` that has begun what is not a picture yet. -/
  painter? : Option Nat := none
  complaint? : Option String := none

private abbrev PageM := ReaderT Setting (StateT State Ps.M)

/-- Runs a program on what the last one has left. Returns what went wrong. What it has begun ends with it then, so that the next program
finds the names, the coordinates and the colour that it counts on. -/
private def attempt (program : ByteArray) : Ps.M (Option String) := do
  let { depth, memory := { scopes, .. }, page := { savedCount, .. }, .. } ← get
  match ← Ps.runProgram program with
  | .finished => return none
  | .refused reason =>
    modify fun s => s.withDepth (min depth s.depth) |>.withMemory ({ · with scopes }) |>.withPage fun page => page.popSaved (page.savedCount - savedCount)
    return some reason
  | .wants need => throw (.wants need)

/-- Does so for a page, which goes on even if something goes wrong. -/
private def run (program : ByteArray) : PageM Unit := do
  let reason? ← attempt program
  let isAtEnd := reason?.any [Ps.needsTooMuch, Ps.takesTooLong].contains
  modify fun s => { s with isReady := false, complaint? := if s.complaint?.isNone || isAtEnd then reason? else s.complaint? }

private def put (piece : Piece) : PageM Unit := modify fun s => { s with pieces := s.pieces.push piece }

/-- Has everything from here on look some way. -/
private def setLook (look : Look) : PageM Unit := do
  let { look := last, .. } ← get
  if look.isLike last then return
  if !last.isLike {} then put (.look "Q".toUTF8)
  if !look.isLike {} then put (.look look.operators)
  modify ({ · with look })

/-- Makes a picture of what programs have painted since the last letter. -/
private def settle : PageM Unit := do
  let some part ← modifyGetThe Ps.Machine (·.takeOff) | return
  setLook {}
  modify fun s => { s with parts := s.parts.push part }
  let { left, low, right, high } := part.box
  let length := Pdf.Measure.ofPoints
  let image := { object := 0, file := "", data := .empty, page := .number (← get).parts.size }
  put (.picture image (length left) ((← read).script.height - length low) (length (right - left)) (length (high - low)) ((← get).painter?.getD 0))
  modify ({ · with painter? := none })

/-! ## Letters in programs -/

/-- Where TeX begins a page, an inch from its left and from its upper edge. -/
private def pageOrigin : Scaled := 4736286

/-- A place as `tex.pro` has it. -/
private def place (x y : Scaled) : Int × Int := (pixels (x - pageOrigin), pixels (y - pageOrigin))

/-- Moves to a place, whatever the last one was. -/
private def moveTo (x y : Scaled) : PageM String := do
  let (x, y) := place x y
  modify ({ · with here? := some (x, y) })
  return s!"{x} {y} a\n"

/-- Moves to a place from the last one. On the same line, a program only says how far that is, as with `dvips`. This matters if the last place was in
another branch of a procedure: a document only looks right if what comes next goes on from where the procedure is. -/
private def goOnTo (x y : Scaled) : PageM String := do
  let some (lastX, lastY) := (← get).here? | moveTo x y
  let to := place x y
  let (x, y) := to
  modify ({ · with here? := some to })
  return if x == lastX && y == lastY then "" else if y == lastY then s!"{x - lastX} w\n" else if x == lastX then s!"{y - lastY} x\n" else s!"{x} {y} a\n"

private def fontName (font : Nat) : String := s!"F{font}"

/-- The commands from `tex.pro` for letters and rules, and what they show letters with. A document can redefine them. -/
private def commandNames : Array String := #["show", "p", "a", "v"]

private def commandsNow : Ps.M (Array (Option Nat)) :=
  commandNames.mapM fun name => return ((← get).lookup? (← Ps.intern name)).bind (·.toKey?)

/-- Has PostScript know the fonts of the page. -/
private def defineFonts : PageM Unit := do
  if (← get).hasFonts then return
  modify ({ · with hasFonts := true })
  let { script := { fonts, .. }, layout := { stretches, .. }, .. } ← read
  let used := stretches.flatten.foldl (init := (#[] : Array Nat)) fun used mark => match mark with
    | .glyph font .. => if used.contains font then used else used.push font
    | _ => used
  let definitions := used.map fun font => fonts.definition (fontName font) (fonts.uses.getD font default)
  run (definitions.foldl (· ++ ·) "TeXDict begin\n".toUTF8 ++ "end\n".toUTF8)

/-- Whether letters can go straight into the PDF here. If so, everything from here on looks as PostScript would have it look. -/
private def isStraight : PageM Bool := do
  let { code, isReady, .. } ← get
  if !code.isEmpty then return false
  if isReady then return true
  let { toTeX, commands, .. } ← read
  let { matrix, clip, paint, mixing, .. } ← Ps.graphics
  let isPlain := (← getThe Ps.Machine).page.unfinished.isEmpty && mixing == {} && !(paint matches .pattern ..)
  if !isPlain || (← commandsNow) != commands then return false
  settle
  setLook { matrix := toTeX * matrix * .scale (1 / pageUnit) (1 / pageUnit), clip, paint }
  modify ({ · with isReady := true })
  return true

/-- Shows the letters and rules of a stretch. -/
private def showStretch (index : Nat) (marks : Array Mark) : PageM Unit := do
  if marks.isEmpty then return
  if ← isStraight then
    modify ({ · with here? := none })
    return ← put (.stretch index)
  defineFonts
  let { fonts, .. } := (← read).script
  for mark in marks do
    let text ← match mark with
      | .glyph font code x y =>
        let move ← goOnTo x y
        let width? := fonts.width? (fonts.uses.getD font default) code.toNat
        modify fun s => { s with here? := return ((← s.here?).1 + (← width?), (← s.here?).2) }
        pure s!"{move}{fontName font}<{(Pdf.Serialize.hexWord code.toNat).drop 2}>p\n"
      | .rule x y width height =>
        let (x, y) := place x y
        pure s!"{x} {y} {max 1 (pixels width)} {max 1 (pixels height)} v\n"
      | _ => pure ""
    modify fun s => { s with code := s.code ++ text.toUTF8 }

/-! ## Specials -/

/-- Whether a program breaks off inside a procedure. -/
private partial def isOpen (program : ByteArray) (position : Nat := 0) (depth : Nat := 0) : Bool :=
  match Ps.Scanner.next program position with
  | (.done, _) => depth > 0
  | (.openBrace, next) => isOpen program next (depth + 1)
  | (.closeBrace, next) => isOpen program next (depth - 1)
  | (_, next) => isOpen program next depth

/-- Runs PostScript after what waits for it. A program that breaks off inside a procedure waits, too, unless it has to be complete. -/
private def perform (text : ByteArray) (isComplete : Bool := false) : PageM Unit := do
  let { code, .. } ← get
  if code.isEmpty && isComplete then run text
  else
    let code := code ++ text
    let waits := isOpen code
    modify ({ · with code := if waits then code else .empty })
    if !waits then run code

/-- Paints a drawing with its origin at a place, and leaves everything else as it was, even if something goes wrong in it. -/
private def draw (x y : Scaled) (text : ByteArray) (settings : String := "") : PageM Unit := do
  perform s!"{← goOnTo x y}@beginspecial {settings}@setspecial\n".toUTF8
  perform text (isComplete := true)
  perform "\n@endspecial\n".toUTF8

/-- Paints a figure from a file. What it says of itself is not about the document, but the package `bookmark` has all bookmarks in one. -/
private def drawFigure (x y : Scaled) (name settings : String) : PageM Unit := do
  let { files, fonts, .. } := (← read).script
  let named := files.fonts.getD name #[]
  let labelled := named.zipIdx.map fun (font, index) => (font, s!"G{index}")
  let definitions := labelled.map fun (font, label) => fonts.definition label font.use
  /- `cmr10 9.96265 fshow` finds a font by its name and its size. -/
  let sizes := (labelled.map (·.1.name)).toList.eraseDups.map fun name =>
    let sizes := labelled.filter (·.1.name == name) |>.map fun (font, label) => s!"{font.size} /{label} "
    s!"/{name} {String.join sizes.toList}{sizes.size} fstore\n"
  if !named.isEmpty then
    perform (definitions.foldl (· ++ ·) "TeXDict begin\n".toUTF8 ++ (String.join sizes ++ "end\n").toUTF8)
  let before := (← getThe Ps.Machine).page.notes.size
  draw x y (files.content name) settings
  modifyThe Ps.Machine (·.withPage fun page =>
    let (notes, own) := (page.notes.extract 0 before, page.notes.extract before page.notes.size)
    { page with notes := notes ++ own.filter fun note => ["ANN", "OUT"].contains note.kind })

private def carryOut (index : Nat) (special : Special) (x y : Scaled) : PageM Unit := do
  let { files, magnification, .. } := (← read).script
  let sketch (command : Drawing → Drawing × String) : PageM Unit := do
    let (drawing, text) := command (← get).drawing
    modify ({ · with drawing })
    if !text.isEmpty then
      modify ({ · with here? := none })
      perform text.toUTF8
  let origin : Point := let (x, y) := place x y; (.ofInt x, .ofInt y)
  match special with
  | .code text before after =>
    /- PostScript does not know of the letters since the last program. -/
    let start ← if before || (← get).isReady then moveTo x y else pure ""
    let stop ← if after then moveTo x y else pure ""
    perform (start.toUTF8 ++ text.push 10 ++ stop.toUTF8)
    if !before then modify ({ · with here? := none })
  | .codeFile name =>
    perform ((← moveTo x y).toUTF8 ++ (files.content name).push 10)
    modify ({ · with here? := none })
  | .drawing text => draw x y text
  | .figure name settings => drawFigure x y name settings
  | .bitmap name size? =>
    let data := files.content name
    let some (width, height) := size?.or ((Pdf.measure data (.number 1) .media 300).toOption.map fun { width, height, .. } => (width, height)) | return
    if data.isEmpty || !(← isStraight) then return
    put (.picture { object := 0, file := name, data } x (y + height) width height index)
  | .tpic command => sketch (·.tpic command origin (.ofNat (resolution * magnification) / 1000))
  | .em command => sketch (·.em command origin)
  | special =>
    if let some colors := (← get).colors.after? special then
      modify ({ · with colors })
      if !(special matches .background _) then perform (colors.now.push 10)

/-! ## The page -/

/-- The coordinates that TeX's places are in, in units of the page. A document can enlarge or turn all pages, which counts as a change of
these. PostScript has rounded where they begin. -/
private def coordinates (height : Float) (now : Matrix) : Matrix :=
  let unit := 72 * pageUnit / resolution.toFloat
  let usual : Matrix := { a := unit, d := -unit, e := 72 * pageUnit, f := (height - 72) * pageUnit }
  let isNear (part : Matrix → Float) (within : Float) : Bool := (part now - part usual).abs < within
  if [(·.a), (·.b), (·.c), (·.d)].all (isNear · 1e-6) && [(·.e), (·.f)].all (isNear · 1) then now else usual

/-- Runs the programs of a page. -/
def Script.print (script : Script) (layout : Layout) (supplies : Ps.Supplies) (work memory : Nat) : Except Ps.Need Printed :=
  let points (length : Scaled) : Float := .ofInt (length * 7200) / (7227 * 65536)
  let { number, colors, specials, stretches, .. } := layout
  let show_ : PageM Unit := do
    /- The last `background` on a page is for all of it. -/
    if let some color := layout.colorsAfter.background? then run ("gsave ".toUTF8 ++ color ++ " clippath fill grestore\n".toUTF8)
    if colors.now != ({} : Colors).now then run (colors.now.push 10)
    for stretch in stretches, index in [0:stretches.size] do
      showStretch index stretch
      if let some { special, x, y, .. } := specials[index]? then
        carryOut index special x y
        if (← get).painter?.isNone && (← getThe Ps.Machine).page.canvas.ink.isSome then modify ({ · with painter? := some index })
    let { code, .. } ← get
    if !code.isEmpty then run code
    run "eop end\n".toUTF8
    settle
    setLook {}
  let act : Ps.M State := do
    let complaint? ← attempt s!"TeXDict begin {number + 1} {number} bop\n".toUTF8
    let { matrix, .. } ← Ps.graphics
    let toTeX := (coordinates (points script.height) matrix).inverse?.elim {} (.scale pageUnit pageUnit * ·)
    let setting := { script, layout, toTeX, commands := ← commandsNow }
    return ((← show_.run setting |>.run { colors, complaint? }).2)
  match act.run (script.prologue.forPage (points script.width) (points script.height) supplies work memory) with
  | .error (.wants need) _ => .error need
  | .error _ _ => .ok { complaint? := "it cannot be run" }
  | .ok { pieces, parts, hasFonts, complaint?, .. } machine => .ok {
    pieces, complaint?, letters? := if hasFonts then some (layout.letters script.fonts) else none, notes := machine.page.notes
    drawings := if parts.isEmpty then .empty else machine.write parts }

end Dvips

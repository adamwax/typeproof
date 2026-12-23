import Dvips.Links
import Dvips.Page
import Font.Virtual
import Pdf.OnePage

/-!
# Printing

The PostScript before the pages of a document runs once. Each page starts from the state that it has left, so pages can be printed at the same
time, and one that somebody waits for can be printed by itself. A process that stays keeps its press, because most of the next document is as
before.
-/

namespace Dvips

open Tex (FileAccess Scaled)

/-! ## What there is to print -/

/-- What has to be known about pages, and about those before them. -/
structure Order where
  files : Files := {}
  /-- All `\special`s up to the last of these pages. -/
  specials : Array Special := #[]
  /-- How many pages come before these, and the colours that they leave. -/
  number : Nat := 0
  colors : Colors := {}

/-- Reads the files that a document names if its pages have gone to a DVI file. Returns it with the fonts of its figures and without virtual
ones. It can be only a part of a document, with some `earlier` pages before it. -/
def Order.ofDocument (access : FileAccess) (document : Tex.Document) (earlier : Array Tex.Page := #[]) : IO (Order × Tex.Document) := do
  if document.dviMagnification?.isNone then return ({}, document)
  let document ← Font.expandVirtualFonts access document
  let before := earlier.flatMap Special.ofPage
  let specials := document.pages.flatMap Special.ofPage
  let files ← Files.read access (before.filter (· matches .headerFile ..) ++ specials)
  let fonts := files.fonts.toArray.flatMap (·.2.map FigureFont.use)
  return ({ files, specials := before ++ specials, number := earlier.size, colors := Colors.after {} before },
    { document with fonts := document.fonts ++ fonts })

/-! ## Before the pages -/

/-- The size of A4 paper, which pages have in TeX Live unless a document says something else. -/
private def usualPaper : Scaled × Scaled := (39158280, 55380996)

/-- What comes before the pages of a document. -/
structure Prologue where
  /-- The files with procedures, by their names. There are none if all pages have only letters and rules. -/
  headers : Array (String × ByteArray)
  /-- The PostScript that `\special`s put there. -/
  codes : Array ByteArray
  /-- How large all pages are. -/
  width : Scaled
  height : Scaled
  magnification : Nat
deriving BEq, Hashable

namespace Prologue

/-- The prologue for an order. It has the files from TeX Live that `dvips` puts there, in the same order, because packages count on that: the
document's own headers come after `tex.pro` and before `special.pro`. An `older` prologue adds what only later pages ask for. -/
private def ofOrder (access : FileAccess) (order : Order) (magnification : Nat) (older? : Option Prologue := none) : IO Prologue := do
  let { files, specials, .. } := order
  let own (name : String) : IO (String × ByteArray) := do
    let some file ← access.read name | throw (.userError s!"TeX Live's package dvips is missing: there is no file {name}")
    return (name, file)
  let named := specials.filterMap fun special => match special with
    | .headerFile name before after => some (name, before.push 10 ++ (files.content name).push 10 ++ after)
    | _ => none
  let hasColors := specials.any (Colors.after? {} · |>.isSome)
  let last := (if files.fonts.isEmpty then #[] else #["finclude.pro"]) ++ #["texps.pro", "special.pro"] ++ if hasColors then #["color.pro"] else #[]
  let headers ← if !specials.any (·.needsPostScript) then pure #[] else
    pure (#[← own "tex.pro", ← own "alt-rule.pro"] ++ named ++ (← last.mapM own))
  let headers := headers.foldl (init := #[]) fun headers header => if headers.any (·.1 == header.1) then headers else headers.push header
  let codes := specials.filterMap fun special => if let .header code := special then some code else none
  let (usualWidth, usualHeight) := older?.elim usualPaper fun { width, height, .. } => (width, height)
  /- The last size in a document counts, as in TeX Live. -/
  let paper? := specials.findSomeRev? fun special => if let .paper width height := special then some (width, height) else none
  let (width, height) := paper?.getD <|
    if specials.any (· matches .landscape) then (max usualWidth usualHeight, min usualWidth usualHeight) else (usualWidth, usualHeight)
  let prologue := { headers, codes, width, height, magnification }
  let some older := older? | return prologue
  return { prologue with
    headers := older.headers ++ headers.filter (!older.headers.contains ·), codes := older.codes ++ codes.filter (!older.codes.contains ·) }

private def programs (prologue : Prologue) : Array ByteArray :=
  let { headers, codes, width, height, magnification } := prologue
  let codes := codes.foldl (init := "TeXDict begin @defspecial\n".toUTF8) fun out code => (out ++ code).push 10
  headers.map (·.2) ++ #[codes ++ "@fedspecial end\n".toUTF8,
    s!"TeXDict begin {width} {height} {magnification} {resolution} {resolution} (document) @start end\n".toUTF8]

/-- Gives pages their size that have only letters and rules. -/
private def fit (prologue : Prologue) (prepared : Pdf.Prepared) : Pdf.Prepared :=
  let { width, height, .. } := prologue
  { prepared with document.pages := prepared.document.pages.map ({ · with width, height }) }

end Prologue

/-- What the pages of a document start from. -/
structure Stage where
  prologue : Prologue
  /-- The state that it has left. -/
  machine : Ps.Machine
  /-- What went wrong. -/
  complaints : Array String

/-! ## The press -/

/-- What is known from the last documents. -/
structure Press where
  supplies : IO.Ref Ps.Supplies
  stage? : IO.Ref (Option Stage)
  /-- What pages came to, by the keys of their layouts. -/
  pages : IO.Ref (Std.HashMap UInt64 Printed)
  /-- How long all pages of the next document may take together, in milliseconds. -/
  patience : IO.Ref Nat

namespace Press

/-- How long all pages may take at most, how long they may at least, and how long a page may that someone waits for. A document with pages that
had no time left has half as much the next time, because several passes can follow each other in the time that there is for a compile. -/
private def mostPatience : Nat := 100000
private def leastPatience : Nat := 20000
private def quickPatience : Nat := 2000

def new : BaseIO Press :=
  return { supplies := ← IO.mkRef { files? := some {} }, stage? := ← IO.mkRef none, pages := ← IO.mkRef {}, patience := ← IO.mkRef mostPatience }

/-- About how many bytes it keeps. -/
def size (press : Press) : BaseIO Nat := return (← press.pages.get).fold (init := 0) fun size _ page => size + page.size

/-- Forgets everything if a file has changed that PostScript has read. -/
private def renew (press : Press) (access : FileAccess) : IO Unit := do
  let files := ((← press.supplies.get).files?.getD {}).toList
  if ← files.allM fun (name, file?) => return (← access.read name) == file? then return
  press.supplies.set { files? := some {} }
  press.stage?.set none
  press.pages.set {}

private def studio (press : Press) (access : FileAccess) (patience : Nat) : BaseIO Ps.Studio :=
  return { read := access.read, supplies := press.supplies, deadline? := some ((← IO.monoMsNow) + patience) }

/-- Runs a prologue, unless it is that of the last document. -/
private def prepare (press : Press) (studio : Ps.Studio) (prologue : Prologue) : IO Stage := do
  if let some stage ← press.stage?.get then if stage.prologue == prologue then return stage
  let (machine, complaints) ← studio.runPrologue prologue.programs
  return { prologue, machine, complaints }

/-- What is wrong with a page that the others have left too little time. -/
private def noTimeLeft : String := "no time left"

/-- Runs the programs of pages, except for those that have run before. Those that had no time left get another chance. -/
private def run (press : Press) (studio : Ps.Studio) (script : Script) (layouts : Array Layout) : IO (Array Printed) := do
  let known ← press.pages.get
  let found := layouts.map fun layout => known[layout.key]?.filter fun page =>
    page.complaint? != some noTimeLeft && page.letters?.all (· == layout.letters script.fonts)
  let new := (layouts.zip found).filterMap fun (layout, found?) => if found?.isNone then some layout else none
  let print (supplies : Ps.Supplies) (work memory : Nat) (layout : Layout) : Except Ps.Need Printed := do
    let printed ← script.print layout supplies work memory
    return if work < Ps.mostWork && printed.complaint? == some Ps.takesTooLong then { printed with complaint? := some noTimeLeft } else printed
  let printed ← studio.forPages print (·.complaint? == some Ps.needsTooMuch) new
  return (found.foldl (init := (#[], 0)) fun (pages, next) found? => match found? with
    | some page => (pages.push page, next)
    | none => (pages.push (printed.getD next default), next + 1)).1

/-- Prints pages that start from a stage. Returns the document with what has become of them, their layouts, and what the programs came to. -/
private def printFrom (press : Press) (studio : Ps.Studio) (order : Order) (prepared : Pdf.Prepared) (stage : Stage) :
    IO (Pdf.Prepared × Array Layout × Array Printed) := do
  let { files, number, colors, .. } := order
  let { document, sources, .. } := prepared
  let { prologue := { width, height, magnification, .. }, machine, .. } := stage
  let script : Script := { files, fonts := { uses := document.fonts, sources }, width, height, magnification, prologue := machine, key := hash stage.prologue }
  press.supplies.modify ({ · with fonts := script.fonts.outlines })
  let layouts := Layout.ofPages script document.pages number colors
  let printed ← press.run studio script layouts
  let (pages, images, last) := (document.pages.zip (layouts.zip printed)).foldl (init := (#[], #[], document.extras.objectCount))
    fun (pages, images, last) (page, layout, printed) =>
      let (marks, own) := printed.fill layout last
      let page := addLinks { page with width, height, marks } layout.number printed.notes (last + own.size)
      (pages.push page, images ++ own, last + own.size + page.annotations.size)
  /- What figures needed is in their pictures now. -/
  let fonts := document.fonts.map ({ · with extras := {} })
  let document := { document with fonts, pages, extras := { document.extras with images, objectCount := last } }
  return ({ prepared with document }, layouts, printed)

/-- Numbers that go up, as in `2-8, 10`. -/
private def listed (numbers : Array Nat) : String :=
  let ranges := numbers.foldl (init := []) fun ranges number => match ranges with
    | (first, last) :: rest => if last + 1 == number then (first, number) :: rest else (number, number) :: ranges
    | [] => [(number, number)]
  ", ".intercalate (ranges.reverse.map fun (first, last) => if first == last then s!"{first}" else s!"{first}-{last}")

/-- What to tell people about pages that have ended early. -/
private def complaints (stage : Stage) (pages : Array Printed) : Array String :=
  let reasons := pages.zipIdx.foldl (init := #[]) fun reasons (page, index) => match page.complaint? with
    | none => reasons
    | some reason => match reasons.findIdx? (·.1 == reason) with
      | some place => reasons.modify place fun (reason, numbers) => (reason, numbers.push (index + 1))
      | none => reasons.push (reason, #[index + 1])
  (stage.complaints.map fun reason => s!"All pages may lack something, because some PostScript before them ended early: {reason}") ++
    reasons.map fun (reason, numbers) =>
      let (pages, whose, them) := if numbers.size == 1 then ("page", "its", "it") else ("pages", "their", "them")
      s!"Something may be missing on {pages} {listed numbers}, because " ++
        if reason == noTimeLeft then s!"there was no time left for {them}. The next compile goes on with {them}"
        else s!"{whose} PostScript ended early: {reason}"

/-- Prints a whole document if its pages have gone to a DVI file. `wait` can do something else until a task has ended. Also returns what to
tell people. -/
def print (press : Press) (access : FileAccess) (order : Order) (prepared : Pdf.Prepared)
    (wait : Task Unit → IO Unit := fun task => discard (IO.wait task)) : IO (Pdf.Prepared × Array String) := do
  let some magnification := prepared.document.dviMagnification? | return (prepared, #[])
  press.renew access
  let prologue ← Prologue.ofOrder access order magnification
  if prologue.headers.isEmpty then
    press.stage?.set none
    press.pages.set {}
    return (prologue.fit prepared, #[])
  let patience ← press.patience.get
  let studio := { ← press.studio access patience with wait }
  let stage ← press.prepare studio prologue
  let (prepared, layouts, printed) ← press.printFrom studio order prepared stage
  press.stage?.set (some stage)
  press.pages.set (.ofArray ((layouts.map (·.key)).zip printed))
  press.patience.set (if printed.any (·.complaint? == some noTimeLeft) then max leastPatience (patience / 2) else mostPatience)
  let notes := stage.machine.page.notes ++ printed.flatMap (·.notes)
  return ({ prepared with document.extras := addDetails prepared.document.extras notes }, order.files.complaints ++ complaints stage printed)

/-- The same for a page that someone waits for. It can start from the prologue of the last whole document if that has all it needs. -/
def printPage (press : Press) (access : FileAccess) (order : Order) (prepared : Pdf.Prepared) : IO Pdf.Prepared := do
  let some magnification := prepared.document.dviMagnification? | return prepared
  let prologue ← Prologue.ofOrder access order magnification ((← press.stage?.get).map (·.prologue))
  if prologue.headers.isEmpty then return prologue.fit prepared
  let studio ← press.studio access quickPatience
  let stage ← press.prepare studio prologue
  let (prepared, layouts, printed) ← press.printFrom studio order prepared stage
  if printed.any (·.complaint?.any [noTimeLeft, Ps.takesTooLong].contains) then throw (.userError Ps.takesTooLong)
  press.pages.modify (·.insertMany ((layouts.map (·.key)).zip printed))
  return { prepared with document.pages := prepared.document.pages.map (Pdf.OnePage.alone {}) }

end Press

end Dvips

import Net.InputFolder
import Pdf.Sources

/-!
Where what a page shows was read. While somebody is in the middle of a command, LaTeX gets a text without that, which nobody has.
So all places have to move to where they are in the text that people have, or a click on the page would lead a few letters too far.
-/

namespace Net

open Collab

/-- Whether pages show a character from one of these spans of a file. -/
def showsAny (sources : Pdf.Sources) (path : String) (spans : List Span) : Bool :=
  let isIn (stretch : Pdf.SourceStretch) (place : Pdf.SourcePlace) : Bool :=
    let last := if stretch.isMoving then place.position + stretch.count - 1 else place.position
    spans.any fun { start, stop } => place.position < stop && start ≤ last && start < stop
  sources.pages.any fun page => page.foldl (init := false) fun found stretch =>
    found || stretch.place?.any fun place => sources.files[place.file]?.any (·.name == path) && isIn stretch place

/-- How far a character that a page shows can be from a place where something was taken away. There can be commands in between. -/
private def margin : Nat := 20

/-- Whether pages show what an edit has done to these spans of a file. If it has only taken something away, that is where the rest
is. -/
def showsChange (sources : Pdf.Sources) (path : String) (spans : List Span) : Bool :=
  showsAny sources path <| spans.map fun span =>
    if span.start < span.stop then span else { start := span.start - margin, stop := span.stop + margin }

/-- Whether pages show something of a file. -/
def shows (sources : Pdf.Sources) (path : String) : Bool :=
  sources.pages.any fun page => page.foldl (init := false) fun found stretch =>
    found || stretch.place?.any fun place => sources.files[place.file]?.any (·.name == path)

/-- No page shows more glyphs and pictures. But an engine could say so, and nobody should wait for that. -/
private def mostGlyphs : Nat := 1000000

/-- The same page with other places. -/
private def movePlaces (page : Pdf.SourcePage) (move : Pdf.SourcePlace → Pdf.SourcePlace) : Pdf.SourcePage :=
  if mostGlyphs < page.foldl (init := 0) fun count stretch => count + stretch.count then default else
    Pdf.Sources.write <| page.foldl (init := #[]) fun stretches stretch =>
      stretch.count.fold (init := stretches) fun k _ stretches =>
        Pdf.Sources.add stretches ((stretch.placeOf? (stretch.first + k)).map move)

/-- Leads to the texts that people have. An engine gives the paths of the files, each of which it has read in some version. One
that is not in the project loses its name. -/
def identify (sources : Pdf.Sources) (versionOf : String → Option Compiler.Version) : Pdf.Sources :=
  let versions := sources.files.map (versionOf ·.name)
  let missing : Array Op := versions.map fun version? => version?.elim [] (·.missing.get)
  let move (file position : Nat) : Nat := (missing.getD file []).move position
  { files := sources.files.zipIdx.map fun ({ lists, .. }, file) => match versions.getD file none with
      | some { name, text, .. } => { name, revision := text.revision, lists := lists.map (move file) }
      | none => { name := "", lists }
    pages := if missing.all (·.isEmpty) then sources.pages else
      sources.pages.map (movePlaces · fun place => { place with position := move place.file place.position }) }

end Net

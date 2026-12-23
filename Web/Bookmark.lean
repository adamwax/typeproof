import Web.Workspace

/-! What a page that loads itself again leaves for the one that takes its place. -/

namespace Web

open Collab

/-- Where someone was, and how the page was set. -/
structure Bookmark where
  theme : Theme
  project : Option ProjectId := none
  doc : Option DocId := none
  /-- Where the selection starts, and where the caret is. -/
  selection : Nat × Nat := (0, 0)
  /-- How far down the text was scrolled, and the size of what showed of it. -/
  top : Float := 0
  width : Float := 0
  height : Float := 0
  /-- What the browser's storage has edits of this file under that the server did not confirm. -/
  edits : Option String := none
  /-- How many files the session of these edits has made. -/
  made : Nat := 0
  zoom : Option Float := none
  /-- How far the PDF was scrolled. -/
  pdf : Float × Float := (0, 0)
  tab : Tab := .source
  showsSide : Bool := true
  sideWidth : Float := 0
  share : Float := 0
  /-- What the person has written for comments and not sent, the last one first. -/
  unfinished : List Unsaid := []
  /-- Whether the keys went to the first of it. -/
  isCommenting : Bool := false
  /-- Whether they went to anything other than the text. -/
  isElsewhere : Bool := false
  /-- The name that a file gets as soon as there is a connection. -/
  naming : Option Naming := none
  /-- What the person was looking for in the text. -/
  finder : Option Finder := none
  /-- The same for the PDF, and where in it they were. -/
  search : Option (Question × TextSpot) := none
deriving Inhabited

namespace Bookmark

instance : Emit Theme := ⟨fun theme out => out.push theme.ctorIdx.toUInt8⟩
instance : Parse Theme := ⟨.oneOf #[.system, .light, .dark]⟩
instance : Emit Tab := ⟨fun tab out => out.push tab.ctorIdx.toUInt8⟩
instance : Parse Tab := ⟨.oneOf #[.files, .source, .pdf]⟩

instance : Emit Question := ⟨fun { query, matchCase, wholeWord } => emit (query, matchCase, wholeWord)⟩
instance : Parse Question where
  parse := return { query := ← parse, matchCase := ← parse, wholeWord := ← parse }

instance : Emit Finder := ⟨fun { toQuestion, replacement, replacing, .. } => emit (toQuestion, replacement, replacing)⟩
instance : Parse Finder where
  parse := return { toQuestion := ← parse, replacement := ← parse, replacing := ← parse }

instance : Emit TextSpot := ⟨fun { page, position } => emit (page, position)⟩
instance : Parse TextSpot := ⟨return { page := ← parse, position := ← parse }⟩

instance : Emit Naming := ⟨fun { doc, parent, kind, text, isFinal, isLeft } =>
  emit (doc, parent, kind == .folder, text, isFinal, isLeft)⟩
instance : Parse Naming where
  parse := return {
    doc := ← parse
    parent := ← parse
    kind := if ← (parse : Parser Bool) then .folder else .file
    text := ← parse
    isFinal := ← parse
    isLeft := ← parse }

instance : Emit Bookmark where
  emit bookmark out := out
    |> emit bookmark.theme
    |> emit bookmark.project
    |> emit bookmark.doc
    |> emit bookmark.selection
    |> emit bookmark.top
    |> emit bookmark.width
    |> emit bookmark.height
    |> emit bookmark.edits
    |> emit bookmark.made
    |> emit bookmark.zoom
    |> emit bookmark.pdf
    |> emit bookmark.tab
    |> emit bookmark.showsSide
    |> emit bookmark.sideWidth
    |> emit bookmark.share
    |> emit (Collab.encode bookmark.unfinished)
    |> emit bookmark.isCommenting
    |> emit bookmark.isElsewhere
    |> emit bookmark.naming
    |> emit bookmark.finder
    |> emit bookmark.search

/-- Reads something at the end that the pages of earlier versions do not leave. -/
private def added {α : Type} [Parse α] (otherwise : α) : Parser α := fun bytes position =>
  if position = bytes.size then some (otherwise, position) else parse bytes position

instance : Parse Bookmark where
  parse := do
    let bookmark : Bookmark := {
      theme := ← parse
      project := ← parse
      doc := ← parse
      selection := ← parse
      top := ← parse
      width := ← parse
      height := ← parse
      edits := ← parse
      made := ← parse
      zoom := ← parse
      pdf := ← parse
      tab := ← parse
      showsSide := ← parse
      sideWidth := ← parse
      share := ← parse
      unfinished := (Collab.decode (← added .empty)).getD []
      isCommenting := ← added false }
    -- Earlier pages took everything outside of the text for a comment.
    return { bookmark with
      isElsewhere := ← added bookmark.isCommenting
      naming := ← added none
      finder := ← added none
      search := ← added none }

/-- `field` is the one that the keys went to. -/
def ofWorkspace (theme : Theme) (workspace : Workspace) (field : Option String) : Bookmark :=
  let { source, files, viewer, tab, showsSide, sideWidth, share, .. } := workspace
  let doc := workspace.chosen <|> workspace.gone.map (·.doc) <|> source.left.map (·.doc)
  let bookmark : Bookmark := {
    theme, project := some workspace.project.id, doc, made := files.made, tab, showsSide, sideWidth, share
    unfinished := Commenting.unfinished source
    isCommenting := source.comments.fields.head?.any fun (first, _) => field == some first.name
    isElsewhere := field != some "input", naming := files.naming.filter (·.isFinal), finder := source.finder
    search := viewer.search.map fun { toQuestion, place, .. } => (toQuestion, place)
    width := source.frame.width, height := source.frame.height, pdf := viewer.place
    edits := (source.shown?.filter fun file => file.hasUnsaved && doc == some file.doc).map (workspace.editsIn · |>.key)
    zoom := match viewer.zoom with
      | .fit => none
      | .times scale => some scale }
  match source.spot.filter (doc == some ·.doc) with
  | some { selection, top, .. } => { bookmark with selection := (selection.anchor, selection.head), top }
  | none => bookmark

/-- Sets a project up that has just been opened. -/
def restore (bookmark : Bookmark) (workspace : Workspace) : Workspace :=
  let { doc, selection := (anchor, head), top, width, height, tab, showsSide, sideWidth, share, .. } := bookmark
  let { files, source, viewer, .. } := workspace
  { workspace with
    tab, showsSide, sideWidth, share
    files := { files with naming := bookmark.naming }
    source := { source with
      left := doc.map fun doc => { doc, selection := { anchor, head }, top, finder := bookmark.finder }
      comments := Commenting.takeUp source.comments bookmark.unfinished bookmark.isCommenting
      frame := { source.frame with width, height } }
    viewer := { viewer with
      left := some bookmark.pdf, zoom := (bookmark.zoom.map .times).getD .fit
      search := bookmark.search.map fun (toQuestion, place) => { toQuestion, place } } }

end Bookmark

end Web

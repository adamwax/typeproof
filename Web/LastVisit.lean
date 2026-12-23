import Web.Bookmark

/-! What the browser remembers of a project, for the next time that somebody opens it. -/

namespace Web

open Collab

/-- Where somebody was in a project, and how they had set the page there. -/
structure LastVisit where
  /-- The file that was on screen. -/
  doc : Option DocId := none
  /-- Where they were in each file, the one on screen first. -/
  places : Array LastPlace := #[]
  openFolders : Array DocId := #[]
  tab : Tab := .source
  showsSide : Bool := true
  sideWidth : Float := 0
  share : Float := 0
  listsComments : Bool := false
  /-- Whether it does so only because they have started a comment. -/
  isForNow : Bool := false
  zoom : Option Float := none
  /-- What was at the corner of the view in the PDF, unless that was at its start. -/
  point : Option PagePoint := none
deriving BEq, Repr, Inhabited

namespace LastVisit

/-- How many projects the browser remembers. -/
def mostProjects : Nat := 50

/-- How many files it remembers in each. -/
def mostFiles : Nat := 20

/-- What the browser remembers a project of somebody by. No name of a person has a blank. -/
def key (user : UserId) (project : ProjectId) : String := s!"{user} {project}"

instance : Emit LastVisit where
  emit visit out := out
    |> emit visit.doc
    |> emit visit.places
    |> emit visit.openFolders
    |> emit visit.tab
    |> emit visit.showsSide
    |> emit visit.sideWidth
    |> emit visit.share
    |> emit visit.listsComments
    |> emit visit.isForNow
    |> emit visit.zoom
    |> emit visit.point

instance : Parse LastVisit where
  parse := return {
    doc := ← parse
    places := ← parse
    openFolders := ← parse
    tab := ← parse
    showsSide := ← parse
    sideWidth := ← parse
    share := ← parse
    listsComments := ← parse
    isForNow := ← parse
    zoom := ← parse
    point := ← parse }

def ofWorkspace (workspace : Workspace) : LastVisit :=
  let { source, files, viewer, tab, showsSide, sideWidth, share, .. } := workspace
  let isHere := files.tree.nodes.contains
  let { isOpen, isOpenForNow, .. } := source.comments
  { doc := workspace.chosen <|> workspace.lastDoc
    places := ((source.allPlaces.filter (isHere ·.doc)).take mostFiles).toArray
    openFolders := (files.openFolders.filter isHere).toArray
    tab, showsSide, sideWidth, share, listsComments := isOpen, isForNow := isOpenForNow
    zoom := match viewer.zoom with
      | .fit => none
      | .times scale => some scale
    point := workspace.lastPoint <|> workspace.pagePoint? }

/-- Sets a project up that has just been opened in a window of this width. What the page before this one has left in it stays. -/
def restore (visit : LastVisit) (width : Float) (workspace : Workspace) : Workspace :=
  let { files, source, viewer, .. } := workspace
  let { doc, places, openFolders, tab, showsSide, sideWidth, share, listsComments, isForNow, zoom, point } := visit
  -- Only a page that has loaded itself again still has the comment that they had started.
  let isOpen := listsComments && (!isForNow || !source.comments.fields.isEmpty)
  { workspace with
    tab, showsSide, share, sideWidth := min sideWidth (width / 2)
    lastDoc := doc, lastPoint := if viewer.left.isSome then none else point
    files := { files with listing := files.listing.withOpen openFolders.toList }
    source := { source with
      places := places.toList.filter fun place => (source.file? place.doc).isNone
      comments := { source.comments with isOpen, isOpenForNow := isOpen && isForNow } }
    viewer := { viewer with zoom := (zoom.map .times).getD .fit } }

end LastVisit

end Web

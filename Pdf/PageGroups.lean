import Pdf.Content
import Std.Data.HashSet

/-! Which transparency groups the pages of a document are. What pdfTeX does shows in its PDFs:

- A page is the group of the first image on it that has one. Forms go through the same steps, but only for what is in them.
- An included page with a group gets a number for it once it is the first on a page or form. When it is drawn for the first
  time, it says what the group of the page or form around it is, whichever image that group came from. Of several, only the
  first does so.
- Pictures that are partly clear share one group. But one that is read while the last page still waits for an included page
  to say what its group is has that group too.
- A group that no image has said anything about is none. -/

namespace Pdf.PageGroups

open Content (Group)

/-- The group that a page has to be for a partly clear picture on it. Without one, Acrobat blends the whole page in the inks
of a printer, which changes its colours. -/
def pictureGroup : Object :=
  .dict ⟨#[("Type", .name "Group"), ("S", .name "Transparency"), ("CS", .name "DeviceRGB"), ("I", .bool true)]⟩

structure State where
  /-- What the images have said about each group. -/
  groups : Array (Option Object) := #[]
  /-- The group of each image. -/
  given : Std.HashMap Nat Nat := {}
  /-- The group that pictures share. -/
  shared? : Option Nat := none
  /-- The group of the last page or form, if no included page has said yet what it is. -/
  waiting? : Option Nat := none
  /-- The images and forms that have been drawn. -/
  drawn : Std.HashSet Nat := {}

abbrev GroupM := StateM State

def newGroup (known? : Option Object) : GroupM Nat :=
  modifyGet fun state => (state.groups.size, { state with groups := state.groups.push known? })

def give (object group : Nat) : GroupM Unit :=
  modify fun state => { state with given := state.given.insert object group }

def shared : GroupM Nat := do
  if let some group := (← get).shared? then return group
  let group ← newGroup pictureGroup
  modify ({ · with shared? := some group })
  return group

/-- Draws an image for the first time. -/
def draw (object : Nat) (group : Group) : GroupM Unit :=
  modify fun state =>
    let state := { state with drawn := state.drawn.insert object }
    match group with
    | .page known => { state with
      groups := state.waiting?.elim state.groups (state.groups.setIfInBounds · known)
      waiting? := none }
    | _ => state

/-- Goes through what a page or form draws, and returns the group that it is. -/
partial def visit (group : Nat → Group) (inForm? : Nat → Option (Array Nat)) (objects : Array Nat) : GroupM (Option Nat) := do
  let { drawn, .. } ← get
  let first? ← (objects.find? (!group · matches .none)).mapM fun object => do
    if let some number := (← get).given[object]? then return number
    let number ← newGroup none
    give object number
    return number
  modify ({ · with waiting? := first? })
  let new := objects.filter (!drawn.contains ·)
  for object in new do draw object (group object)
  for object in new do
    if let some inside := inForm? object then discard <| visit group inForm? inside
  return first?

/-- Reads an image, and puts it in the PDF if that has to be at once. -/
def read (group : Nat → Group) (image : Tex.PdfTex.Image) : GroupM Unit := do
  let { object, isImmediate, .. } := image
  if group object matches .picture then
    let number ← (← get).waiting?.elim shared pure
    give object number
    if isImmediate then modify ({ · with waiting? := some number })
  if isImmediate then draw object (group object)

/-- The group that each page has to be, given what is on the pages and in the forms. -/
def ofPages (images : Array Tex.PdfTex.Image) (forms : Array Tex.PdfTex.Form) (group : Nat → Group)
    (inForm? : Nat → Option (Array Nat)) (pages : Array (Array Nat)) : Array (Option Object) :=
  let visitForm (object : Nat) : GroupM Unit := do
    draw object .none
    discard <| visit group inForm? ((inForm? object).getD #[])
  /- What was done between the pages, with the number of pages before it, and the object, whose number says what came first. -/
  let steps : Array (Nat × Nat × GroupM Unit) :=
    images.map (fun image => (image.pagesBefore, image.object, read group image)) ++
    forms.filterMap fun form => return (← form.pagesBefore?, form.object, visitForm form.object)
  let steps := steps.qsort (·.2.1 < ·.2.1)
  let visitPage (page : Array Nat × Nat) : GroupM (Option Nat) := do
    for (pagesBefore, _, step) in steps do
      if pagesBefore == page.2 then step
    visit group inForm? page.1
  let (found, { groups, .. }) := (pages.zipIdx.mapM visitPage).run {}
  found.map fun number? => do groups[← number?]?.join

end Pdf.PageGroups

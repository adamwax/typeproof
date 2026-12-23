import Collab.FileTree

/-! The rows of the list of files, and what else follows from the tree. -/

namespace Web

open Collab

/-- A row of the list. -/
structure Leaf where
  doc : DocId
  node : Node
  depth : Nat
  /-- Its place among everything in the same folder, counted from one. -/
  place : Nat
  siblings : Nat
deriving Repr, Inhabited

/--
The tree with the folders that are open, and what takes a while to work out from them. That is kept,
because the page is drawn again after every key, and a project can have thousands of files.
-/
structure Listing where
  private mk ::
  tree : FileTree
  openFolders : List DocId
  /-- The rows, from top to bottom. -/
  leaves : Array Leaf
  /-- The TeX files that are in no folder. -/
  atTop : List (DocId × Node)
  /-- Every file with its path, in the order of the paths. -/
  paths : Thunk (Array (DocId × String))

namespace Listing

/-- A run of digits in a name, or of anything else. Numbers come first. -/
inductive Run where
  | number (value : Nat) (written : String)
  | word (text : String)
deriving Ord

/-- Splits a name into words and numbers, so that `fig2` comes before `fig10`. -/
def sortKey (name : String) : List Run :=
  let flush (run : List Char) : List Run :=
    if run.isEmpty then []
    else
      let text := String.ofList run.reverse
      match text.toNat? with
      | some number => [.number number text]
      | none => [.word text.toLower]
  let (parts, run) := name.toList.foldl (init := (([] : List Run), ([] : List Char)))
    fun (parts, run) c =>
      if run.head?.any (·.isDigit != c.isDigit) then (parts ++ flush run, [c]) else (parts, c :: run)
  parts ++ flush run

/-- What a folder holds, as it is listed: folders first, and then by name. -/
def sorted (children : List (DocId × Node)) : List (DocId × Node) :=
  let keyed := children.map fun (doc, node) => (sortKey node.name, doc, node)
  let sorted := keyed.mergeSort fun (key, _, node) (otherKey, _, other) =>
    if node.kind != other.kind then node.kind == .folder else compare key otherKey != .gt
  sorted.map (·.2)

private def rowsOf (tree : FileTree) (openFolders : List DocId) : Array Leaf :=
  let families : Std.HashMap (Option DocId) (List (DocId × Node)) :=
    tree.nodes.toList.foldl (init := {}) fun families (doc, node) =>
      families.alter node.parent fun known => some ((doc, node) :: known.getD [])
  let rec go (parent : Option DocId) (depth : Nat) : Nat → List Leaf
    | 0 => []
    | fuel + 1 =>
      let children := sorted (families.getD parent [])
      let siblings := children.length
      (children.zipIdx 1).flatMap fun ((doc, node), place) =>
        { doc, node, depth, place, siblings } ::
          if node.kind == .folder && openFolders.contains doc then go (some doc) (depth + 1) fuel else []
  (go none 0 (tree.nodes.size + 1)).toArray

private def make (tree : FileTree) (openFolders : List DocId) (paths : Thunk (Array (DocId × String))) :
    Listing :=
  let leaves := rowsOf tree openFolders
  let atTop := leaves.toList.filterMap fun { doc, node, depth, .. } =>
    if depth = 0 && node.kind == .file && node.name.toLower.endsWith ".tex" then some (doc, node) else none
  { tree, openFolders, leaves, atTop, paths }

def of (tree : FileTree) (openFolders : List DocId := []) : Listing :=
  make tree openFolders (Thunk.mk fun _ => tree.files.toArray.qsort fun (_, path) (_, other) => path < other)

instance : Inhabited Listing := ⟨of ∅⟩

/-- The same tree with other folders open. -/
def withOpen (listing : Listing) (openFolders : List DocId) : Listing :=
  if openFolders == listing.openFolders then listing else make listing.tree openFolders listing.paths

end Listing

end Web

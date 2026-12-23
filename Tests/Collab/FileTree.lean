import Collab.FileTree
import Tests.Collab.Random

/-! The file tree, compared with a direct reading of its rules on a plain list of nodes. -/

namespace CollabTests

open Collab

abbrev Model := List (DocId × Node)

namespace Model

/-- A node and everything below it. -/
def below (model : Model) (id : DocId) : List DocId := Id.run do
  let mut found := [id]
  for _ in model do
    for (child, node) in model do
      if node.parent.any found.contains && !found.contains child then found := child :: found
  return found

def fits (model : Model) (id : DocId) (node : Node) : Bool :=
  !["", ".", ".."].contains node.name && !node.name.contains '/' && !node.name.contains '\x00' &&
    node.parent.all (fun parent => (model.lookup parent).any (·.kind == .folder)) &&
    model.all fun (other, sibling) =>
      other == id || sibling.parent != node.parent || sibling.name != node.name

def replace (model : Model) (id : DocId) (node : Node) : Model :=
  model.map fun entry => if entry.1 == id then (id, node) else entry

def change (model : Model) : TreeChange → Option Model
  | .create id node => do
    guard ((model.lookup id).isNone && model.fits id node)
    return (id, node) :: model
  | .rename id name => do
    let node := { ← model.lookup id with name }
    guard (model.fits id node)
    return model.replace id node
  | .move id parent => do
    let node := { ← model.lookup id with parent }
    guard (model.fits id node && !parent.any (model.below id).contains)
    return model.replace id node
  | .delete id => do
    guard (model.lookup id).isSome
    return model.filter fun entry => !(model.below id).contains entry.1
  | .replace id other => do
    let node ← model.lookup id
    guard (node.kind == .file && (model.lookup other).isNone)
    return model.map fun entry => if entry.1 == id then (other, node) else entry

end Model

def randomTreeChange : Gen TreeChange := do
  let id := pick #["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"]
  let parent := do if (← below 3) = 0 then return none else return some (← id)
  let name := pick #["x", "y", "z", "main.tex", "", "..", "a/b"]
  match ← below 12 with
  | 0 | 1 | 2 | 3 =>
    let kind ← pick #[.file, .folder, .folder]
    return .create (← id) { parent := ← parent, name := ← name, kind }
  | 4 | 5 => return .rename (← id) (← name)
  | 6 | 7 | 8 => return .move (← id) (← parent)
  | 9 | 10 => return .replace (← id) (← id)
  | _ => return .delete (← id)

def fileTrees (runs changes : Nat) : IO Bool := do
  let check : ExceptT String Gen (Nat × Nat) := do
    let mut accepted := 0
    let mut largest := 0
    for _ in [0:runs] do
      let mut tree : FileTree := ∅
      let mut model : Model := []
      for _ in [0:changes] do
        let change ← randomTreeChange
        match tree.change change, model.change change with
        | none, none => pure ()
        | some nextTree, some nextModel =>
          tree := nextTree
          model := nextModel
          accepted := accepted + 1
          largest := max largest model.length
          let nodes := tree.nodes.toList
          unless nodes = model.mergeSort (·.1 ≤ ·.1) do throw s!"wrong nodes after {repr change}"
          unless (FileTree.ofList nodes).map (·.nodes.toList) = some nodes do
            throw s!"a stored tree does not load after {repr change}"
          let paths := tree.files.map (·.2)
          unless paths.eraseDups.length = nodes.countP (·.2.kind = .file) do
            throw s!"a file has no path of its own after {repr change}"
        | _, _ => throw s!"the rules say otherwise about {repr change}"
    return (accepted, largest)
  match check.run.run' (mkStdGen 2) with
  | .ok (accepted, largest) =>
    IO.println s!"file trees: {runs * changes} changes went by the rules"
    IO.println s!"  {accepted} were allowed, and the largest tree had {largest} nodes"
    return true
  | .error reason =>
    IO.eprintln s!"FAILED file trees: {reason}"
    return false

end CollabTests

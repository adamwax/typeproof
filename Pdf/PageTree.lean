import Std.Data.HashSet
import Pdf.File
import Pdf.Geometry

/-! The trees of a PDF that lead to its pages and to named destinations. Damaged files can make them lead
back to themselves, so every walk remembers where it has been. -/

namespace Pdf

/-- A page's dictionary, with what it inherits. -/
structure Leaf where
  /-- The number of the page's object. -/
  object : Nat
  dict : Dict
deriving Inhabited

namespace File

def deepestTree : Nat := 64

def inheritedKeys : List String := ["Resources", "MediaBox", "CropBox", "Rotate"]

/-- A box of a page. One that doesn't have four numbers counts as missing. -/
def box? (file : File) (page : Dict) (key : String) : Option Rectangle := do
  let numbers ← (file.getItems page key).mapM Object.toFloat?
  if numbers.size == 4 then Rectangle.ofFloats? numbers else none

/-- How much of a turn a page is shown with, in quarters clockwise. -/
def quarterTurns (file : File) (page : Dict) : Int :=
  let degrees := (file.get page "Rotate").toInt?.getD 0
  if degrees % 90 == 0 then degrees / 90 % 4 else 0

/-- The entries of a page or of a part of the tree, with those it inherits. It has the resources of both, as in other
readers, though the PDF standard says that its own replace the inherited ones. -/
def inherit (file : File) (own above : Dict) : Dict :=
  let own : Dict := ⟨own.entries.filter fun (key, _) => !["MediaBox", "CropBox"].contains key || (file.box? own key).isSome⟩
  let both := own.merge above
  let inherited := file.getDict above "Resources"
  if inherited.isEmpty || !own.contains "Resources" then both
  else
    let resources := inherited.entries.foldl (init := file.getDict own "Resources") fun resources (kind, more) =>
      match file.get resources kind, file.resolve more with
      | .null, _ => resources.insert kind more
      | .dict own, .dict more => resources.insert kind (.dict (own.merge more))
      | _, _ => resources
    both.insert "Resources" (.dict resources)

/-- Adds the pages under a node of the page tree. -/
def addPages (file : File) : (depth : Nat) → (node : Object) → (above : Dict) → Array Leaf × Std.HashSet Nat →
    Array Leaf × Std.HashSet Nat
  | depth + 1, .ref number _, above, (pages, seen) =>
    if seen.contains number then (pages, seen)
    else
      let seen := seen.insert number
      let dict := (file.object number).toDict
      if dict.contains "Kids" then
        let own : Dict := ⟨dict.entries.filter fun (key, _) => inheritedKeys.contains key⟩
        (file.get dict "Kids").toItems.foldl (init := (pages, seen)) fun found kid =>
          file.addPages depth kid (file.inherit own above) found
      else if dict.isEmpty then (pages, seen)
      else (pages.push { object := number, dict := file.inherit dict above }, seen)
  | _, _, _, found => found

def pages (file : File) : Array Leaf :=
  (file.addPages deepestTree (file.catalog.get "Pages") {} (#[], {})).1

/-- Adds the entries of a name tree. -/
def addNames (file : File) : (depth : Nat) → (node : Object) → Std.HashMap String Object × Std.HashSet Nat →
    Std.HashMap String Object × Std.HashSet Nat
  | 0, _, found => found
  | depth + 1, node, (names, seen) =>
    let number := match node with | .ref number _ => number | _ => 0
    if number != 0 && seen.contains number then (names, seen)
    else
      let dict := (file.resolve node).toDict
      let items := (file.get dict "Names").toItems
      let names := (items.size / 2).fold (init := names) fun index _ names =>
        match file.resolve items[2 * index]! with
        | .string key => names.insert (Syntax.latin1 key) items[2 * index + 1]!
        | _ => names
      (file.get dict "Kids").toItems.foldl (init := (names, seen.insert number)) fun found kid =>
        file.addNames depth kid found

/-- Every destination that has a name. -/
def destinations (file : File) : Std.HashMap String Object :=
  let names := (file.getDict file.catalog "Dests").entries.foldl (init := {}) fun names (key, value) =>
    names.insert key value
  (file.addNames deepestTree ((file.getDict file.catalog "Names").get "Dests") (names, {})).1

end File

end Pdf

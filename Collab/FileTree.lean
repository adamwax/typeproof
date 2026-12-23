import Std.Data.ExtTreeMap
import Std.Data.HashMap
import Collab.Message

namespace Collab

abbrev Nodes := Std.ExtTreeMap DocId Node

/-- Names must work as one component of a path. -/
def nameAllowed (name : String) : Bool :=
  name != "" && name != "." && name != ".." && name.toList.all fun c => c != '/' && c != '\x00'

/-- The longest name of a file or folder, in bytes. The usual disks take no longer one. -/
def longestName : Nat := 255

/-- The longest path inside a project, in bytes. Every system can take it together with the folder that the project is in. -/
def longestPath : Nat := 500

/-- Why something cannot be `new`, if that is too long. It may be as long as it was, because some projects are older than these
limits. -/
private def tooLong? (what : String) (most : Nat) (new : String) (old : Thunk (Option String) := .pure none) : Option String :=
  let size := new.utf8ByteSize
  if most < size && old.get.all (·.utf8ByteSize < size) then some s!"{what} too long: {size} bytes, and {most} are the most." else none

/-- Why nothing new can have a name, if so. The end of a line in one breaks lists and what programs print. Projects from before
keep such names, so `nameAllowed` has nothing against them. -/
def nameProblem? (name : String) : Option String :=
  let isControl (c : Char) : Bool := c.toNat < 32 || 127 ≤ c.toNat && c.toNat < 160
  if name.contains '/' then some "A name cannot contain a slash."
  else if name.any isControl then some "A name cannot contain a line end, a tab, or another control character."
  else if nameAllowed name then tooLong? "This name is" longestName name
  else some s!"Nothing can be called “{name}”."

/-- Why nothing new can have a path whose names are all right, if so. -/
def pathProblem? (path : String) : Option String :=
  tooLong? "This path is" longestPath path

/-- The path of a file that is named from a folder, unless it leads out of the project. -/
def pathFrom? (folder name : String) : Option String := do
  let namesIn (path : String) : List String := (path.splitOn "/").filter fun name => !name.isEmpty && name != "."
  let names ← (namesIn name).foldlM (init := (namesIn folder).reverse) fun names name =>
    if name == ".." then names.tail? else some (name :: names)
  return "/".intercalate names.reverse

/-- Whether nobody misses what is at a path: what macOS puts there for itself, such as the picture of a folder, and what Git keeps
beside the files. -/
def isClutter (path : String) : Bool :=
  let names := path.splitOn "/"
  path.startsWith "__MACOSX/" || [".DS_Store", "Icon\r"].contains (names.getLastD "") || names.contains ".git"

namespace Nodes

theorem size_erase_lt {nodes : Nodes} {id : DocId} {node : Node} (found : nodes[id]? = some node) :
    Std.ExtTreeMap.size (nodes.erase id) < Std.ExtTreeMap.size nodes := by
  have mem : id ∈ nodes := Std.ExtTreeMap.isSome_getElem?_iff_mem.1 (by simp [found])
  have : nodes.size ≠ 0 := by
    rw [ne_eq, ← Std.ExtTreeMap.eq_empty_iff_size_eq_zero]
    rintro rfl
    simp at mem
  rw [Std.ExtTreeMap.size_erase, ite_eq_left (Std.ExtTreeMap.mem_iff_contains.1 mem)]
  omega

/-- Whether going up from `parent` reaches the top of the project through folders other than `id`. -/
def avoids (nodes : Nodes) (id : DocId) (parent : Option DocId) : Bool :=
  match parent with
  | none => true
  | some folder =>
    match _found : nodes[folder]? with
    | some node =>
      folder != id && node.kind == .folder && avoids (nodes.erase folder) id node.parent
    | none => false
termination_by nodes.size
decreasing_by exact size_erase_lt _found

/-- Whether a node other than `id` already has this name in this folder. -/
def taken (nodes : Nodes) (id : DocId) (parent : Option DocId) (name : String) : Bool :=
  nodes.toList.any fun (other, node) => other != id && node.parent == parent && node.name == name

/-- Removes a node and everything below it. -/
def remove (nodes : Nodes) (id : DocId) : Nodes :=
  nodes.filter fun other node => other != id && nodes.avoids id node.parent

/-- The names from the top of the project down to a node, in front of `below`. -/
def trail (nodes : Nodes) (id : DocId) (below : List String) : Option (List String) :=
  match _found : nodes[id]? with
  | none => none
  | some node =>
    match node.parent with
    | none => some (node.name :: below)
    | some parent => trail (nodes.erase id) parent (node.name :: below)
termination_by nodes.size
decreasing_by exact size_erase_lt _found

/-- A finite chain of folders leads from `parent` to the top, and every folder on it is `allowed`. -/
inductive Climbs (nodes : Nodes) (allowed : DocId → Prop) : Option DocId → Prop
  | top : Climbs nodes allowed none
  | up {id : DocId} {node : Node} (found : nodes[id]? = some node) (folder : node.kind = .folder)
      (ok : allowed id) (above : Climbs nodes allowed node.parent) : Climbs nodes allowed (some id)

/-- The node `id` is in `folder`, directly or further down. -/
inductive Inside (nodes : Nodes) (folder : DocId) : DocId → Prop
  | direct {id : DocId} {node : Node} (found : nodes[id]? = some node)
      (parent : node.parent = some folder) : Inside nodes folder id
  | deeper {id between : DocId} {node : Node} (found : nodes[id]? = some node)
      (parent : node.parent = some between) (inside : Inside nodes folder between) :
      Inside nodes folder id

structure Valid (nodes : Nodes) : Prop where
  names_allowed {id : DocId} {node : Node} : nodes[id]? = some node → nameAllowed node.name
  names_unique {a b : DocId} {x y : Node} : nodes[a]? = some x → nodes[b]? = some y →
    x.parent = y.parent → x.name = y.name → a = b
  climbs {id : DocId} {node : Node} : nodes[id]? = some node → Climbs nodes (fun _ => True) node.parent

theorem getElem?_erase_eq_some {nodes : Nodes} {id other : DocId} {node : Node} :
    (nodes.erase id)[other]? = some node ↔ other ≠ id ∧ nodes[other]? = some node := by
  rw [Std.ExtTreeMap.getElem?_erase]
  by_cases h : id = other
  · simp [h]
  · simp [h, Ne.symm h]

theorem getElem?_insert_eq_some {nodes : Nodes} {id other : DocId} {node new : Node} :
    (nodes.insert id new)[other]? = some node ↔
      (other = id ∧ new = node) ∨ (other ≠ id ∧ nodes[other]? = some node) := by
  rw [Std.ExtTreeMap.getElem?_insert]
  by_cases h : id = other
  · simp [h]
  · simp [h, Ne.symm h]

theorem avoids_some {nodes : Nodes} {id folder : DocId} :
    nodes.avoids id (some folder) = true ↔ ∃ node, nodes[folder]? = some node ∧ folder ≠ id ∧
      node.kind = .folder ∧ avoids (nodes.erase folder) id node.parent = true := by
  rw [avoids]
  split <;> simp_all [and_assoc]

def Within (small large : Nodes) : Prop :=
  ∀ (id : DocId) (node : Node), small[id]? = some node → large[id]? = some node

theorem Within.erase {small large : Nodes} (within : Within small large) (id : DocId) :
    Within (small.erase id) (large.erase id) := fun other node h => by
  rw [getElem?_erase_eq_some] at h ⊢
  exact ⟨h.1, within other node h.2⟩

theorem within_erase (nodes : Nodes) (id : DocId) : Within (nodes.erase id) nodes :=
  fun _ _ h => (getElem?_erase_eq_some.1 h).2

theorem avoids_mono {small large : Nodes} {id : DocId} {parent : Option DocId}
    (within : Within small large) (reach : small.avoids id parent = true) :
    large.avoids id parent = true := by
  fun_induction Nodes.avoids small id parent generalizing large with
  | case1 => rw [Nodes.avoids]
  | case2 nodes folder node found ih =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at reach
    exact avoids_some.2 ⟨node, within _ _ found, reach.1.1, reach.1.2, ih (within.erase folder) reach.2⟩
  | case3 => contradiction

theorem climbs_of_avoids {small nodes : Nodes} {id : DocId} {parent : Option DocId}
    (within : Within small nodes) (reach : small.avoids id parent = true) :
    Climbs nodes (· ≠ id) parent := by
  fun_induction Nodes.avoids small id parent with
  | case1 => exact .top
  | case2 small folder node found ih =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at reach
    exact .up (within _ _ found) reach.1.2 reach.1.1
      (ih (fun _ _ h => within _ _ (within_erase _ _ _ _ h)) reach.2)
  | case3 => contradiction

theorem Climbs.mono {small large : Nodes} {before after : DocId → Prop} {parent : Option DocId}
    (climbs : Climbs small before parent)
    (keep : ∀ (id : DocId) (node : Node), small[id]? = some node → before id →
      large[id]? = some node ∧ after id) : Climbs large after parent := by
  induction climbs with
  | top => exact .top
  | up found folder ok _ ih => exact .up (keep _ _ found ok).1 folder (keep _ _ found ok).2 ih

theorem Climbs.insert {nodes : Nodes} {id : DocId} {node : Node} {parent : Option DocId}
    (climbs : Climbs nodes (fun _ => True) parent)
    (same : ∀ old, nodes[id]? = some old → old.kind = node.kind)
    (above : Climbs nodes (· ≠ id) node.parent) :
    Climbs (nodes.insert id node) (fun _ => True) parent := by
  have new : Climbs (nodes.insert id node) (fun _ => True) node.parent :=
    above.mono fun _ _ found ok => ⟨getElem?_insert_eq_some.2 (.inr ⟨ok, found⟩), trivial⟩
  induction climbs with
  | top => exact .top
  | @up other old found folder _ _ ih =>
    by_cases h : other = id
    · subst h
      exact .up (getElem?_insert_eq_some.2 (.inl ⟨rfl, rfl⟩)) (same old found ▸ folder) trivial new
    · exact .up (getElem?_insert_eq_some.2 (.inr ⟨h, found⟩)) folder trivial ih

theorem Inside.up {nodes : Nodes} {id folder above : DocId} {node : Node}
    (inside : nodes.Inside folder id) (found : nodes[folder]? = some node)
    (parent : node.parent = some above) : nodes.Inside above id := by
  induction inside with
  | direct there eq => exact .deeper there eq (.direct found parent)
  | deeper there eq _ ih => exact .deeper there eq ih

theorem Climbs.not_inside {nodes : Nodes} {allowed : DocId → Prop} {parent : Option DocId}
    (climbs : Climbs nodes allowed parent) {id : DocId} {node : Node} (found : nodes[id]? = some node)
    (eq : node.parent = parent) : ¬nodes.Inside id id := by
  induction climbs generalizing id node with
  | top =>
    rintro (⟨there, parent⟩ | ⟨there, parent, _⟩) <;>
      · obtain rfl := Option.some.inj (found.symm.trans there)
        simp [eq] at parent
  | up above _ _ _ ih =>
    rintro (⟨there, parent⟩ | ⟨there, parent, inside⟩) <;>
      obtain rfl := Option.some.inj (found.symm.trans there) <;>
      obtain rfl := Option.some.inj (eq.symm.trans parent)
    · exact ih above rfl (.direct found eq)
    · exact ih above rfl (inside.up found eq)

theorem taken_eq_false {nodes : Nodes} {id : DocId} {parent : Option DocId} {name : String} :
    nodes.taken id parent name = false ↔ ∀ (other : DocId) (node : Node), nodes[other]? = some node →
      node.parent = parent → node.name = name → other = id := by
  simp only [taken, List.any_eq_false, Prod.forall, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  refine forall_congr' fun other => forall_congr' fun node => forall_congr' fun _ => ?_
  by_cases h : other = id <;> simp [h]

theorem Valid.insert {nodes : Nodes} (valid : nodes.Valid) {id : DocId} {node : Node}
    (allowed : nameAllowed node.name) (reach : nodes.avoids id node.parent = true)
    (free : nodes.taken id node.parent node.name = false)
    (same : ∀ old, nodes[id]? = some old → old.kind = node.kind) :
    Valid (Std.ExtTreeMap.insert nodes id node) := by
  have above := climbs_of_avoids (fun _ _ h => h) reach
  rw [taken_eq_false] at free
  constructor
  · intro other new found
    rcases getElem?_insert_eq_some.1 found with ⟨_, rfl⟩ | ⟨_, found⟩
    · exact allowed
    · exact valid.names_allowed found
  · intro a b x y foundA foundB parents names
    rcases getElem?_insert_eq_some.1 foundA with ⟨rfl, rfl⟩ | ⟨_, oldA⟩ <;>
      rcases getElem?_insert_eq_some.1 foundB with ⟨rfl, rfl⟩ | ⟨_, oldB⟩
    · rfl
    · exact (free b y oldB parents.symm names.symm).symm
    · exact free a x oldA parents names
    · exact valid.names_unique oldA oldB parents names
  · intro other new found
    rcases getElem?_insert_eq_some.1 found with ⟨_, rfl⟩ | ⟨_, found⟩
    · exact (above.mono fun _ _ found _ => ⟨found, trivial⟩).insert same above
    · exact (valid.climbs found).insert same above

theorem getElem?_remove_eq_some {nodes : Nodes} {id other : DocId} {node : Node} :
    (nodes.remove id)[other]? = some node ↔
      nodes[other]? = some node ∧ other ≠ id ∧ nodes.avoids id node.parent = true := by
  rw [remove, Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff]
  simp

theorem climbs_remove {small nodes : Nodes} {id : DocId} {parent : Option DocId}
    (within : Within small nodes) (reach : small.avoids id parent = true) :
    Climbs (nodes.remove id) (fun _ => True) parent := by
  fun_induction Nodes.avoids small id parent with
  | case1 => exact .top
  | case2 small folder node found ih =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at reach
    have within' : Within (small.erase folder) nodes := fun _ _ h => within _ _ (within_erase _ _ _ _ h)
    exact .up (getElem?_remove_eq_some.2 ⟨within _ _ found, reach.1.1, avoids_mono within' reach.2⟩)
      reach.1.2 trivial (ih within' reach.2)
  | case3 => contradiction

theorem Valid.remove {nodes : Nodes} (valid : nodes.Valid) (id : DocId) : (nodes.remove id).Valid where
  names_allowed found := valid.names_allowed (getElem?_remove_eq_some.1 found).1
  names_unique foundA foundB :=
    valid.names_unique (getElem?_remove_eq_some.1 foundA).1 (getElem?_remove_eq_some.1 foundB).1
  climbs found := climbs_remove (fun _ _ h => h) (getElem?_remove_eq_some.1 found).2.2

theorem Valid.empty : Valid ∅ := by
  constructor <;> simp

end Nodes

/-- The files and folders of a project. Every value of this type is a tree with unique names. -/
structure FileTree where
  nodes : Nodes
  valid : nodes.Valid

namespace FileTree

instance : EmptyCollection FileTree := ⟨⟨∅, .empty⟩⟩
instance : Inhabited FileTree := ⟨∅⟩

/-- No folder is inside itself, directly or further down. -/
theorem not_inside_itself (tree : FileTree) (id : DocId) : ¬tree.nodes.Inside id id := fun inside =>
  match inside with
  | .direct found _ | .deeper found _ _ => (tree.valid.climbs found).not_inside found rfl inside

def place (tree : FileTree) (id : DocId) (node : Node)
    (same : ∀ old, tree.nodes[id]? = some old → old.kind = node.kind) : Option FileTree :=
  if ok : nameAllowed node.name ∧ tree.nodes.avoids id node.parent = true ∧
      tree.nodes.taken id node.parent node.name = false then
    some ⟨Std.ExtTreeMap.insert tree.nodes id node, tree.valid.insert ok.1 ok.2.1 ok.2.2 same⟩
  else none

/--
Fails, leaving the tree as it was, when a node is missing or already exists, a name is not allowed or
already taken in its folder, a parent is not a folder, a folder would move into itself, or something
would replace a folder.
-/
def change (tree : FileTree) : TreeChange → Option FileTree
  | .create id node =>
    if fresh : tree.nodes[id]? = none then tree.place id node (by simp [fresh]) else none
  | .rename id name =>
    match found : tree.nodes[id]? with
    | some node => tree.place id { node with name } (by simp [found])
    | none => none
  | .move id parent =>
    match found : tree.nodes[id]? with
    | some node => tree.place id { node with parent } (by simp [found])
    | none => none
  | .delete id => if id ∈ tree.nodes then some ⟨tree.nodes.remove id, tree.valid.remove id⟩ else none
  | .replace id other =>
    match tree.nodes[id]? with
    | some node =>
      if fresh : node.kind = .file ∧ tree.nodes[other]? = none then
        place ⟨tree.nodes.remove id, tree.valid.remove id⟩ other node fun _ found => by
          simp [Nodes.getElem?_remove_eq_some, fresh.2] at found
      else none
    | none => none

/-- Rebuilds a tree that was stored or sent. Fails when the nodes do not form a valid tree. -/
def ofList (list : List (DocId × Node)) : Option FileTree :=
  let nodes : Nodes := .ofList list
  let owners : Std.HashMap (Option DocId × String) DocId :=
    list.foldl (fun owners (id, node) => owners.insert (node.parent, node.name) id) ∅
  if ok : nodes.toList.all fun (id, node) => nameAllowed node.name && nodes.avoids id node.parent &&
      owners[(node.parent, node.name)]? == some id then
    have ok (id : DocId) (node : Node) (found : nodes[id]? = some node) :
        nameAllowed node.name = true ∧ nodes.avoids id node.parent = true ∧
          owners[(node.parent, node.name)]? = some id := by
      have := List.all_eq_true.1 ok (id, node) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.2 found)
      simpa [and_assoc] using this
    some { nodes, valid := {
      names_allowed := fun found => (ok _ _ found).1
      names_unique := fun {a b x y} foundA foundB parents names => by
        have := (ok a x foundA).2.2
        rw [parents, names, (ok b y foundB).2.2] at this
        exact (Option.some.inj this).symm
      climbs := fun found =>
        (Nodes.climbs_of_avoids (fun _ _ h => h) (ok _ _ found).2.1).mono fun _ _ h _ => ⟨h, trivial⟩ } }
  else none

/-- The path of a node from the top of the project, such as `chapters/intro.tex`. -/
def path (tree : FileTree) (id : DocId) : Option String :=
  (tree.nodes.trail id []).map "/".intercalate

/-- Every file with its path. -/
def files (tree : FileTree) : List (DocId × String) :=
  tree.nodes.toList.filterMap fun (id, node) =>
    if node.kind = .file then (tree.path id).map (id, ·) else none

/-- Why nobody can turn `before` into `after`, if the name or the path of one of these files and folders gets too long. -/
def lengthProblem? (before after : FileTree) (ids : List DocId := after.nodes.keys) : Option String :=
  ids.findSome? fun id => do
    let { name, .. } ← after.nodes[id]?
    tooLong? s!"The name “{name}” would be" longestName name (before.nodes[id]?.map (·.name)) <|>
      tooLong? s!"The path of “{name}” would be" longestPath (← after.path id) (before.path id)

/-- What a folder contains directly. `none` is the top of the project. -/
def children (tree : FileTree) (parent : Option DocId) : List (DocId × Node) :=
  tree.nodes.toList.filter fun (_, node) => node.parent = parent

end FileTree

end Collab

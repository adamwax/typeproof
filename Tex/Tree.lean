/-!
# Finding files in TeX trees

Macros name a file without its folder. A TeX tree has a list of all its files, `ls-R`, and the root of a TeX Live
installation has several trees. A full installation has 200 000 files or more, and a job needs a few hundred of them at
most. So the lists stay in one piece, and a table says where in them each name is.
-/

namespace Tex

/-- A folder with files for TeX. -/
structure Folder where
  path : String
  /-- A file is taken from the folder with the lowest rank that has it. -/
  rank : Nat

/-- A TeX tree. Its files have numbers, in the order of `list` and from 1 on. An object for each of them would take a tenth
of a short job to make and to free, so what is known about them is in arrays. -/
structure Tree where
  /-- The files as `ls-R` has them: a line that starts with `./` names a folder, and those after it what is in it. -/
  list : ByteArray
  folders : Array Folder := #[]
  /-- The last file in each bucket, or 0. The hash of a name says in which bucket it is. -/
  lasts : Array Nat := .replicate (list.size / 32 + 1) 0
  /-- The file before each one in its bucket, or 0. -/
  previous : Array Nat := #[0]
  /-- Which of `folders` each file is in. -/
  folderOf : Array Nat := #[0]
  /-- Where the name of each file is in `list`. -/
  names : Array Nat := #[0]

namespace Tree

/-- Adds a byte to what has been hashed. -/
@[inline] private def mix (hash : UInt64) (byte : UInt8) : UInt64 :=
  hash * 31 + byte.toUInt64

@[inline] private def bucketOf (tree : Tree) (hash : UInt64) : Nat :=
  (hash % tree.lasts.size.toUInt64).toNat

/-- Adds the file in the last folder whose name is at `start`. -/
@[inline] private def addFile (tree : Tree) (start : Nat) (hash : UInt64) : Tree :=
  let bucket := tree.bucketOf hash
  let last := tree.lasts[bucket]!
  { tree with
    lasts := tree.lasts.set! bucket tree.names.size
    previous := tree.previous.push last
    folderOf := tree.folderOf.push (tree.folders.size - 1)
    names := tree.names.push start }

/-- Makes the table for the tree at `root`, of the files in some parts of it. -/
def ofList (root : String) (parts : List String) (list : ByteArray) : Tree :=
  go 0 0 0 false { list }
where
  /-- The folder that the line between `start` and `stop` names, if it is in one of the parts. -/
  folder? (start stop : Nat) : Option Folder := do
    let folder ← String.fromUTF8? (list.extract (start + 2) (stop - 1))
    let rank ← parts.findIdx? (s!"{folder}/".startsWith ·)
    return { path := s!"{root}/{folder}", rank }
  /-- Goes on from `place`, in the line that begins at `start`. `hash` is of the part of the line before `place`. -/
  go (start place : USize) (hash : UInt64) (isWanted : Bool) (tree : Tree) : Tree :=
    if inside : place < list.usize then
      have := USize.lt_iff_toNat_lt.mp inside
      let byte := list.uget place (Nat.lt_of_lt_of_le this (by simp [Nat.mod_le]))
      if byte != '\n'.toUInt8 then go start (place + 1) (mix hash byte) isWanted tree
      else if list.get! start.toNat == '.'.toUInt8 && list.get! (start.toNat + 1) == '/'.toUInt8 then
        match folder? start.toNat place.toNat with
        | some folder => go (place + 1) (place + 1) 0 true { tree with folders := tree.folders.push folder }
        | none => go (place + 1) (place + 1) 0 false tree
      else
        let tree := if isWanted && start != place then tree.addFile start.toNat hash else tree
        go (place + 1) (place + 1) 0 isWanted tree
    else tree
  termination_by list.usize.toNat - place.toNat
  decreasing_by all_goals
    have : (place + 1).toNat = place.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this list.usize.toNat_lt_size)
    omega

/-- Whether a list has `word` at `start`. -/
private def hasAt (list : ByteArray) (start : Nat) (word : ByteArray) : Bool :=
  list.extract start (start + word.size) == word

/-- The folders that have a file, the best one first. -/
def foldersOf (tree : Tree) (name : String) : Array Folder := Id.run do
  let line := name.toUTF8.push '\n'.toUInt8
  let mut folders := []
  let mut file := tree.lasts.getD (tree.bucketOf (name.toUTF8.foldl mix 0)) 0
  while file != 0 do
    if hasAt tree.list tree.names[file]! line then
      if let some folder := tree.folders[tree.folderOf[file]!]? then folders := folder :: folders
    file := tree.previous[file]!
  return folders.toArray.insertionSort (·.rank < ·.rank)

/-- The names of the files that end in one of these. Capital letters make no difference. -/
def filesEnding (tree : Tree) (endings : List String) : Array String :=
  let endings := endings.map (·.toLower.toUTF8)
  tree.names.filterMap fun start => do
    let stop ← lineEnd tree.list start (tree.list.size - start)
    guard (endings.any fun ending => start + ending.size ≤ stop && isAlike tree.list (stop - ending.size) ending)
    String.fromUTF8? (tree.list.extract start stop)
where
  lineEnd (list : ByteArray) (place : Nat) : Nat → Option Nat
    | 0 => none
    | left + 1 => if list.get! place == '\n'.toUInt8 then some place else lineEnd list (place + 1) left
  isAlike (list : ByteArray) (start : Nat) (word : ByteArray) : Bool :=
    word.size.all fun i _ => (Char.ofUInt8 (list.get! (start + i))).toLower.toUInt8 == word.get! i

/-- Lists the files of a tree that has no `ls-R`, except for what is in `tlpkg`. That comes and goes while packages are
installed. -/
def listFiles (root : String) : IO ByteArray := do
  let mut list := ByteArray.empty
  for path in ← System.FilePath.walkDir root fun folder => return folder.fileName != some "tlpkg" do
    let folder := (path.parent.getD root).toString.drop (root.length + 1)
    list := list ++ s!"./{folder}:\n{path.fileName.getD ""}\n".toUTF8
  return list

end Tree

/-- TeX trees. The first one that has a file is the best one to take it from. -/
abbrev Trees := Array Tree

namespace Trees

/-- The parts of a tree to look in for a job that uses LaTeX, or for another one. -/
def parts (isLatex : Bool) (isXeTeX : Bool := false) : List String :=
  let macros := match isLatex, isXeTeX with
    | true, false => ["latex", "generic"]
    | true, true => ["xelatex", "latex", "xetex", "generic"]
    | false, false => ["plain", "generic", "latex"]
    | false, true => ["xetex", "plain", "generic", "latex"]
  macros.map (s!"tex/{·}/") ++ ["tex/", "metafont/", "fonts/", "makeindex/", "dvips/"]

/-- Finds the files in some parts of the trees at the given paths, or of the trees that TeX Live has there. A file is taken
from the first of these parts that has it. -/
def loadParts (roots parts : List String) : IO Trees := do
  let mut trees := #[]
  for root in roots do
    let inner := ["texmf-local", "texmf-config", "texmf-var", "texmf-dist"].map (s!"{root}/{·}")
    let inner ← inner.filterM fun tree => (System.FilePath.mk tree).isDir
    for root in if inner.isEmpty then [root] else inner do
      trees := trees.push (.ofList root parts (← IO.FS.readBinFile s!"{root}/ls-R" <|> Tree.listFiles root))
  return trees

/-- Finds the files for a job of TeX in the trees at the given paths, or in the trees that TeX Live has there. -/
def load (roots : List String) (isLatex : Bool) (isXeTeX : Bool := false) : IO Trees :=
  loadParts roots (parts isLatex isXeTeX)

/-- The paths at which a file may be, the best one first. The name can start with the last part of its folder. -/
def find (trees : Trees) (name : String) : Array String :=
  let parts := name.splitOn "/"
  let file := parts.getLastD ""
  let ending := "/".intercalate ("" :: parts.dropLast)
  trees.flatMap fun tree =>
    ((tree.foldersOf file).filter (·.path.endsWith ending)).map fun folder => s!"{folder.path}/{file}"

end Trees

end Tex

import Std.Data.HashSet
import Store.Hex
import Store.Sha1

/-!
What Git keeps: files, folders and commits. Each is named by the SHA-1 hash of what it holds, so none can change under its
name.
-/

namespace Git

/-- The name of an object, which is a hash of 20 bytes. -/
structure Id where
  bytes : ByteArray
  size_bytes : bytes.size = 20
deriving DecidableEq

namespace Id

/-- Any eight bytes of a hash make a good hash. -/
instance : Hashable Id where
  hash id := (List.range 8).foldl (init := 0) fun out i => out <<< 8 ||| (id.bytes[i]?.getD 0).toUInt64

/-- What stands in a list of names where there is none. -/
def zero : Id := { bytes := ⟨.replicate 20 0⟩, size_bytes := rfl }

instance : Inhabited Id := ⟨zero⟩

instance : ToString Id := ⟨fun id => Store.toHex id.bytes⟩
instance : Repr Id := ⟨fun id _ => toString id⟩

/-- Reads the 20 bytes from `start` on. -/
def read? (data : ByteArray) (start : Nat) : Option Id :=
  let bytes := data.extract start (start + 20)
  if size_bytes : bytes.size = 20 then some { bytes, size_bytes } else none

def digit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else
    let c := c.toLower
    if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

def ofHex? (text : String) : Option Id := do
  let digits ← text.toList.mapM digit?
  read? (go digits .empty) 0 |>.filter fun _ => digits.length == 40
where
  go : List Nat → ByteArray → ByteArray
    | high :: low :: rest, out => go rest (out.push (16 * high + low).toUInt8)
    | _, out => out

end Id

inductive Kind where
  | commit
  | tree
  | blob
  /-- A name for a commit, with who gave it and why. -/
  | tag
deriving Repr, BEq, DecidableEq, Inhabited

def Kind.name : Kind → String
  | .commit => "commit"
  | .tree => "tree"
  | .blob => "blob"
  | .tag => "tag"

def idOf (kind : Kind) (content : ByteArray) : Id :=
  let header := s!"{kind.name} {content.size}\x00"
  let hasher := ({} : Store.Sha1.Hasher).add header.toUTF8 |>.add content
  { bytes := hasher.finish, size_bytes := hasher.size_finish }

/-! ## Folders -/

inductive Mode where
  | file
  /-- A file that may be run as a program. -/
  | program
  | folder
  /-- A symbolic link. Its content is where it leads. -/
  | link
  /-- A commit of another repository. -/
  | repository
deriving Repr, BEq, DecidableEq, Inhabited

def Mode.digits : Mode → String
  | .file => "100644"
  | .program => "100755"
  | .folder => "40000"
  | .link => "120000"
  | .repository => "160000"

/-- Very old commits have files that the group may write to, which Git takes for files like the others. -/
def Mode.ofDigits? : String → Option Mode
  | "100644" | "100664" => some .file
  | "100755" => some .program
  | "40000" | "040000" => some .folder
  | "120000" => some .link
  | "160000" => some .repository
  | _ => none

/-- Something in a folder. Git does not say how the bytes of a name are to be read. -/
structure Item where
  mode : Mode
  name : ByteArray
  id : Id
deriving Inhabited

/-- What Git sorts by. The name of a folder counts as if it ended in a slash. -/
private def Item.key (item : Item) : ByteArray :=
  if item.mode == .folder then item.name.push '/'.toUInt8 else item.name

/-- Whether bytes come before others. A start of something comes before it. -/
private def isBefore (one other : ByteArray) (index : Nat := 0) : Bool :=
  if h : index < one.size ∧ index < other.size then
    if one[index] = other[index] then isBefore one other (index + 1) else one[index] < other[index]
  else one.size < other.size
termination_by one.size - index

def writeTree (items : Array Item) : ByteArray :=
  let sorted := items.map (fun item => (item.key, item)) |>.qsort fun (one, _) (other, _) => isBefore one other
  sorted.foldl (init := .empty) fun out (_, item) =>
    out ++ s!"{item.mode.digits} ".toUTF8 ++ item.name |>.push 0 |> (· ++ item.id.bytes)

/-- The place of a byte, looked for from `start` on. -/
def find? (data : ByteArray) (byte : UInt8) (start : Nat) : Option Nat :=
  if h : start < data.size then
    if data[start] = byte then some start else find? data byte (start + 1)
  else none
termination_by data.size - start

theorem find?_bounds {data : ByteArray} {byte : UInt8} {start found : Nat} (h : find? data byte start = some found) :
    start ≤ found ∧ found < data.size := by
  fun_induction find? data byte start with
  | case1 start inside => cases h; omega
  | case2 start inside _ ih => have := ih h; omega
  | case3 => contradiction

/-- What is in a folder, or `none` if this is no folder, has something twice, or is not in order. -/
def readTree? (data : ByteArray) : Option (Array Item) := do
  let items ← go 0 none #[]
  -- Between a file and a folder of the same name there can be others.
  let folders := items.filter (·.mode == .folder)
  guard (folders.isEmpty || (Std.HashSet.ofArray (items.map (·.name))).size == items.size)
  return items
where
  go (start : Nat) (last : Option ByteArray) (items : Array Item) : Option (Array Item) :=
    if start < data.size then
      match _space : find? data ' '.toUInt8 start with
      | none => none
      | some modeEnd =>
        match _zero : find? data 0 (modeEnd + 1) with
        | none => none
        | some nameEnd =>
          match (String.fromUTF8? (data.extract start modeEnd)).bind Mode.ofDigits?, Id.read? data (nameEnd + 1) with
          | some mode, some id =>
            let item : Item := { mode, name := data.extract (modeEnd + 1) nameEnd, id }
            if last.all (isBefore · item.key) then go (nameEnd + 21) (some item.key) (items.push item) else none
          | _, _ => none
    else some items
  termination_by data.size - start
  decreasing_by have := find?_bounds _space; have := find?_bounds _zero; omega

/-! ## Commits -/

/-- Who did something, and when. -/
structure Signature where
  name : String
  email : String
  /-- Seconds since 1970. -/
  time : Nat
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString Signature :=
  ⟨fun { name, email, time } => s!"{name} <{email}> {time} +0000"⟩

structure Commit where
  tree : Id
  parents : List Id
  author : Signature
  committer : Signature
  message : String
deriving Repr, Inhabited

def writeCommit (commit : Commit) : ByteArray :=
  let parents := String.join (commit.parents.map fun parent => s!"parent {parent}\n")
  s!"tree {commit.tree}\n{parents}author {commit.author}\ncommitter {commit.committer}\n\n{commit.message}\n".toUTF8

/-- What of a commit matters to a server. The rest can be in any encoding and have any form. -/
structure CommitLinks where
  tree : Id
  parents : List Id
  /-- When it was made, in seconds since 1970. -/
  time : Nat
deriving Repr, Inhabited

def readCommit? (data : ByteArray) : Option CommitLinks := do
  let (tree, start) ← link "tree" 0
  let (parents, start) := parentsFrom start []
  -- The line of the author comes first.
  let committer ← find? data '\n'.toUInt8 start
  let stop ← find? data '\n'.toUInt8 (committer + 1)
  let words := (String.fromUTF8Lossy (data.extract (committer + 1) stop)).splitOn " "
  let time ← words.reverse[1]?.bind (·.toNat?)
  guard (words.head? == some "committer")
  return { tree, parents, time }
where
  /-- Reads a line with a word and the name of an object. Returns where the next line begins. -/
  link (word : String) (start : Nat) : Option (Id × Nat) := do
    let idStart := start + word.utf8ByteSize + 1
    let line ← String.fromUTF8? (data.extract start (idStart + 41))
    let id ← (line.dropPrefix? s!"{word} ").bind fun rest => (rest.copy.dropSuffix? "\n").map (·.copy)
    return (← Id.ofHex? id, idStart + 41)
  parentsFrom (start : Nat) (parents : List Id) : List Id × Nat :=
    if start < data.size then
      match link "parent" start with
      | some (parent, next) => if start < next then parentsFrom next (parent :: parents) else (parents.reverse, start)
      | none => (parents.reverse, start)
    else (parents.reverse, start)
  termination_by data.size - start

end Git

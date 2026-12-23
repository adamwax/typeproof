import Git.Object

/-!
How `git` and a server talk: in lines, each with its length in front, in four hexadecimal digits that count too. A length
of zero ends a list of lines.
-/

namespace Git.Wire

private def hexDigits (value : Nat) : (count : Nat) → List UInt8
  | 0 => []
  | count + 1 => (Nat.digitChar (value >>> (4 * count) % 16)).toUInt8 :: hexDigits value count

/-- The most bytes that a line can hold. -/
def longestLine : Nat := 65516

def line (content : ByteArray) : ByteArray :=
  (hexDigits (content.size + 4) 4).toByteArray ++ content

def textLine (text : String) : ByteArray :=
  line s!"{text}\n".toUTF8

def flush : ByteArray := "0000".toUTF8

inductive Packet where
  | flush
  | line (content : ByteArray)
deriving Inhabited

/-- The length that a line begins with. -/
private def size? (data : ByteArray) (start : Nat) : Option Nat := do
  let digits ← String.fromUTF8? (data.extract start (start + 4))
  digits.toList.foldlM (init := 0) fun value c => (16 * value + ·) <$> Id.digit? c

/-- Reads what begins at `start`. Returns also where the next begins. -/
def read? (data : ByteArray) (start : Nat) : Option (Packet × Nat) :=
  if data.size < start + 4 then none
  else
    match size? data start with
    | none => none
    | some size =>
      if size = 0 then some (.flush, start + 4)
      else if size < 4 ∨ data.size < start + size then none
      else some (.line (data.extract (start + 4) (start + size)), start + size)

theorem read?_bounds {data : ByteArray} {start next : Nat} {packet : Packet} (h : read? data start = some (packet, next)) :
    start < next ∧ next ≤ data.size := by
  unfold read? at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · cases h; omega
      · split at h
        · contradiction
        · cases h; omega

/-- Reads lines up to the end of the list. The line break at the end of each is left out. Returns also where the list
ends, or `none` if this is not a list of lines. -/
def readList? (data : ByteArray) (start : Nat) (lines : Array String := #[]) : Option (Array String × Nat) :=
  match _found : read? data start with
  | some (.flush, next) => some (lines, next)
  | some (.line content, next) =>
    let line := String.fromUTF8Lossy content
    readList? data next (lines.push ((line.dropSuffix? "\n").getD line.toSlice).copy)
  | none => none
termination_by data.size - start
decreasing_by have := read?_bounds _found; omega

/-- What a client gets beside the pack, or instead of it. -/
inductive Band where
  | data
  /-- Shown to whoever runs `git`, behind "remote:". -/
  | words
  /-- Ends everything. -/
  | failure
deriving Inhabited

private def Band.number : Band → UInt8
  | .data => 1
  | .words => 2
  | .failure => 3

/-- Writes bytes for one of the bands, in as many lines as they take. -/
def banded (band : Band) (content : ByteArray) : ByteArray :=
  let most := longestLine - 1
  (List.range ((content.size + most - 1) / most)).foldl (init := .emptyWithCapacity (content.size + content.size / 8192 + 8)) fun out i =>
    let size := min most (content.size - i * most)
    let out := (hexDigits (size + 5) 4).foldl .push out |>.push band.number
    content.copySlice (i * most) out out.size size false

/--
What a server says before anything else: its last commit, the name of its branch and, behind a zero, its `abilities`. A client
that `readsHead` also wants to know which branch it is to work on. If there is no commit, only the abilities are left.
-/
def advertisement (service branch : String) (head : Option Id) (abilities : List String) (readsHead : Bool := false) :
    ByteArray :=
  let abilities := " ".intercalate abilities
  let names := match head with
    | some head => ((if readsHead then ["HEAD"] else []) ++ [s!"refs/heads/{branch}"]).map (s!"{head} {·}")
    | none => [s!"{Id.zero} capabilities^\{}"]
  let lines := (names.head?.map (s!"{·}\x00{abilities}")).toList ++ names.tail
  textLine s!"# service={service}" ++ flush ++ lines.foldl (init := .empty) (· ++ textLine ·) ++ flush

end Git.Wire

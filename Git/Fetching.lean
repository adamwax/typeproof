import Git.Shelf
import Git.Wire

/-! Giving commits to whoever clones or pulls. -/

namespace Git

/-- What a client asks for that wants to have commits. -/
structure Fetch where
  wants : List Id := []
  /-- What the client can do. -/
  abilities : List String := []
  /-- Commits of the client whose parents it does not have. -/
  shallow : List Id := []
  /-- How many commits it wants from the last one back, unless that is all. -/
  depth : Option Nat := none
  haves : List Id := []
  /-- Whether the pack is to come now. Otherwise the client wants to hear first which of its commits are known here. -/
  isDone : Bool := false
deriving Repr, Inhabited

namespace Fetch

private def malformed : String := "That is not a request of git."

private def readWish (fetch : Fetch) (line : String) : Except String Fetch := do
  let words := (line.splitOn " ").filter (· != "")
  match words with
  | "want" :: id :: abilities =>
    let some id := Id.ofHex? id | throw malformed
    return { fetch with
      wants := fetch.wants ++ [id], abilities := if fetch.wants.isEmpty then abilities else fetch.abilities }
  | ["shallow", id] =>
    let some id := Id.ofHex? id | throw malformed
    return { fetch with shallow := id :: fetch.shallow }
  | ["deepen", depth] =>
    let some depth := depth.toNat? | throw malformed
    return { fetch with depth := if depth == 0 then none else some depth }
  | _ => throw malformed

/-- Reads the lines behind the wishes. Ends of lists among them mean nothing. -/
private def readRest (body : ByteArray) (start : Nat) (fetch : Fetch) : Except String Fetch :=
  if start < body.size then
    match _found : Wire.readList? body start with
    | some (lines, next) => do
      let mut fetch := fetch
      for line in lines do
        match line.splitOn " " with
        | ["have", id] =>
          let some id := Id.ofHex? id | throw malformed
          fetch := { fetch with haves := id :: fetch.haves }
        | _ => throw malformed
      if start < next then readRest body next fetch else throw malformed
    | none => throw malformed
  else return fetch
termination_by body.size - start

/-- Reads a request. One without wishes comes from a client that only tries whether it is let in. -/
def parse (body : ByteArray) : Except String Fetch := do
  -- What says that the pack is to come ends the request, and no list.
  let last := Wire.textLine "done"
  let (body, isDone) :=
    if body.extract (body.size - last.size) body.size == last then
      (body.extract 0 (body.size - last.size) ++ Wire.flush, true)
    else (body, false)
  let some (lines, next) := Wire.readList? body 0 | throw malformed
  let fetch ← lines.foldlM readWish { isDone }
  let fetch ← readRest body next fetch
  return { fetch with haves := fetch.haves.reverse }

end Fetch

/-! ## Which commits -/

/-- Commits that a client gets. -/
private structure Selection where
  commits : Array Id
  /-- Commits that it has and that came right before those. -/
  edge : Std.HashSet Id := ∅
  shallow : List Id := []
  unshallow : List Id := []

/-- A commit whose turn comes, the latest first. -/
private structure Turn where
  id : Id
  time : Nat

private def Turn.insert (turn : Turn) : List Turn → List Turn
  | [] => [turn]
  | next :: rest => if next.time ≤ turn.time then turn :: next :: rest else next :: turn.insert rest

/--
The commits that lead to those that a client `wants`, without those that it has. It goes back in time from both, so that it
need not look at everything that has ever been.
-/
private def select (wants haves : List Id) (shallow : Std.HashSet Id) : Shelving Selection := do
  let mut has : Std.HashMap Id Bool := ∅
  let mut turns : List Turn := []
  for (id, isKnown) in haves.map (·, true) ++ wants.map (·, false) do
    unless has.contains id do
      has := has.insert id isKnown
      turns := Turn.insert { id, time := (← Shelf.linksOf id).time } turns
  let mut commits := #[]
  let mut edge : Std.HashSet Id := ∅
  repeat
    -- What comes before commits that the client has, it has as well.
    if turns.all fun turn => has.getD turn.id false then break
    let { id, .. } :: rest := turns | break
    turns := rest
    let isKnown := has.getD id false
    unless isKnown do commits := commits.push id
    if isKnown && shallow.contains id then continue
    for parent in (← Shelf.linksOf id).parents do
      match has[parent]? with
      | some false => if isKnown then has := has.insert parent true
      | some true => pure ()
      | none =>
        has := has.insert parent isKnown
        turns := Turn.insert { id := parent, time := (← Shelf.linksOf parent).time } turns
  for id in commits do
    for parent in (← Shelf.linksOf id).parents do
      if has.getD parent false then edge := edge.insert parent
  return { commits := commits.filter (!has.getD · false), edge }

/-- The same if the client wants only the last `depth` commits. -/
private def selectLast (wants haves : List Id) (shallow : Std.HashSet Id) (depth : Nat) : Shelving Selection := do
  let mut has : Std.HashSet Id := ∅
  let mut waiting := haves
  repeat
    let id :: rest := waiting | break
    waiting := rest
    unless has.contains id do
      has := has.insert id
      unless shallow.contains id do waiting := (← Shelf.linksOf id).parents ++ waiting
  let mut within : Std.HashSet Id := ∅
  let mut found := #[]
  let mut last := wants
  let mut left := depth
  repeat
    if left == 0 || last.isEmpty then break
    left := left - 1
    let mut next := []
    for id in last do
      unless within.contains id do
        within := within.insert id
        found := found.push id
        next := (← Shelf.linksOf id).parents ++ next
    last := next
  let mut cut := []
  let mut whole := []
  let mut edge : Std.HashSet Id := ∅
  for id in found do
    let { parents, .. } ← Shelf.linksOf id
    if parents.all within.contains then
      if shallow.contains id then whole := id :: whole
    else cut := id :: cut
    unless has.contains id do
      for parent in parents do
        if has.contains parent then edge := edge.insert parent
  return { commits := found.filter (!has.contains ·), edge, shallow := cut, unshallow := whole }

/-! ## Which objects -/

/-- A pack that can be sent. All that it needs is there already, so nothing can change it any more. -/
structure Parcel where
  count : Nat := 0
  /-- Bytes that make up entries. -/
  pieces : Array (IO ByteArray) := #[]

/-- Pieces are not longer than this, unless an object is. -/
private def pieceSize : Nat := 1024 * 1024

/-- Notes a folder and everything in it that has not been `seen`. -/
private partial def noteFolder (id : Id) (seen : Std.HashSet Id) (new : Array Id) : Shelving (Std.HashSet Id × Array Id) := do
  if seen.contains id then return (seen, new)
  let mut seen := seen.insert id
  let mut new := new.push id
  let some items := readTree? (← Shelf.read id) | throw <| .userError s!"the folder {id} is damaged"
  for { mode, id, .. } in items do
    match mode with
    | .folder => (seen, new) ← noteFolder id seen new
    | .repository => pure ()
    | .file | .program | .link =>
      unless seen.contains id do
        seen := seen.insert id
        new := new.push id
  return (seen, new)

private def uploaded (shelf : Shelf) (doc : Collab.DocId) : IO ByteArray := do
  let content ← IO.FS.readBinFile (shelf.folder.upload doc)
  return entryStart (.inl .blob) content.size ++ wrapped content

/-- Cuts a piece off once it is needed. -/
@[noinline] private def cut (bytes : ByteArray) (index : Nat) : IO ByteArray :=
  return bytes.extract (index * pieceSize) ((index + 1) * pieceSize)

/-- Everything that there is. -/
private def everything : Shelving Parcel := do
  let shelf ← get
  let pieces := #[shelf.entries, shelf.added].flatMap fun bytes =>
    (Array.range ((bytes.size + pieceSize - 1) / pieceSize)).map (cut bytes)
  let uploads := shelf.objects.valuesArray.filterMap fun { place, .. } =>
    match place with
    | .upload doc => some (uploaded shelf doc)
    | .entry .. => none
  return { count := shelf.objects.size, pieces := pieces ++ uploads }

/-- The objects of some commits, without those of the commits before them. If the client `takesThin` packs, a delta can be
of an object that it has. -/
private def objectsOf (selection : Selection) (takesThin : Bool) : Shelving Parcel := do
  let mut seen : Std.HashSet Id := ∅
  for commit in selection.edge do
    seen := (← noteFolder (← Shelf.linksOf commit).tree seen #[]).1
  let before := seen
  let mut new := #[]
  for commit in selection.commits.reverse do
    new := new.push commit
    (seen, new) ← noteFolder (← Shelf.linksOf commit).tree seen new
  let sent := Std.HashSet.ofArray new
  let shelf ← get
  let mut pieces := #[]
  let mut last := ByteArray.empty
  for id in new do
    let some { kind, place, base, .. } := shelf.objects[id]? | throw <| .userError s!"the object {id} is missing"
    match place with
    | .upload doc => pieces := pieces.push (uploaded shelf doc)
    | .entry start stop =>
      let isUseful := base.all fun base => sent.contains base || takesThin && before.contains base
      let entry ← if !isUseful then wholeEntry kind <$> Shelf.read id
        else if start < shelf.entries.size then pure (shelf.entries.extract start stop)
        else pure (shelf.added.extract (start - shelf.entries.size) (stop - shelf.entries.size))
      last := last ++ entry
      if pieceSize < last.size then
        let piece := last
        pieces := pieces.push (pure piece)
        last := .empty
  let rest := last
  return { count := new.size, pieces := if rest.isEmpty then pieces else pieces.push (pure rest) }

/-! ## Answers -/

/-- What a client gets that wants to have commits: some lines, and then a pack if it is time for one. -/
structure FetchAnswer where
  lines : ByteArray := .empty
  parcel : Option Parcel := none

/-- Answers a request. `head` is the last commit. -/
def Fetch.answer (fetch : Fetch) (head : Id) : Shelving FetchAnswer := do
  let { wants, abilities, shallow, depth, haves, isDone } := fetch
  if wants.isEmpty then return {}
  let isCommit (shelf : Shelf) (id : Id) : Bool := shelf.kindOf? id == some .commit
  let shelf ← get
  if let some id := wants.find? (!isCommit shelf ·) then
    return { lines := Wire.line s!"ERR There is no commit {id} here.".toUTF8 }
  let common := haves.filter (isCommit shelf)
  let known := Std.HashSet.ofList shallow
  let selected ← depth.mapM (selectLast wants common known)
  let mut lines := ByteArray.empty
  if let some { shallow, unshallow, .. } := selected then
    for id in shallow do lines := lines ++ Wire.line s!"shallow {id}".toUTF8
    for id in unshallow do lines := lines ++ Wire.line s!"unshallow {id}".toUTF8
    lines := lines ++ Wire.flush
    if haves.isEmpty && !isDone then return { lines }
  let status? := if abilities.contains "multi_ack_detailed" then some " common"
    else if abilities.contains "multi_ack" then some " continue" else none
  match status?, common with
  | _, [] => lines := lines ++ Wire.textLine "NAK"
  | none, first :: _ => lines := lines ++ Wire.textLine s!"ACK {first}"
  | some status, last :: _ =>
    for id in common do lines := lines ++ Wire.textLine s!"ACK {id}{status}"
    lines := lines ++ Wire.textLine (if isDone then s!"ACK {last}" else "NAK")
  unless isDone do return { lines }
  let parcel ← match selected with
    | some selection => objectsOf selection (abilities.contains "thin-pack")
    | none =>
      if common.isEmpty && wants == [head] then everything
      else objectsOf (← select wants common known) (abilities.contains "thin-pack")
  return { lines, parcel := some parcel }

end Git

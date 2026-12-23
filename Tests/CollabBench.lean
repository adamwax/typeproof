import Collab.Client
import Collab.Codec
import Collab.Document

/-!
How long small edits to a large document take, on the server and in a client.
Run with `lake exe bench-collab [characters]`.
-/

namespace CollabBench

open Collab

def sample (length : Nat) (line : String) : String := Id.run do
  let mut text := ""
  for _ in [0:length / line.length + 1] do
    text := text ++ line
  return (text.take length).copy

def micros (nanos : Nat) : String :=
  s!"{nanos / 1000}.{nanos % 1000 / 100} µs"

/-- Runs an action `count` times, each on what the last one returned, and prints how long it took. -/
def measure {α : Type} (name : String) (count : Nat) (initial : α) (action : Nat → α → IO α) :
    IO α := do
  let mut state := initial
  let mut times := Array.emptyWithCapacity count
  for index in [0:count] do
    let before ← IO.monoNanosNow
    state ← action index state
    times := times.push ((← IO.monoNanosNow) - before)
  let sorted := times.qsort (· < ·)
  let average := micros (times.foldl (· + ·) 0 / count)
  let slow := micros (sorted[count * 99 / 100]?.getD 0)
  let slowest := micros (sorted[count - 1]?.getD 0)
  IO.println s!"  {name}: average {average}, 99% within {slow}, slowest {slowest}"
  return state

/-- A place that jumps around in a text. -/
def place (index length : Nat) : Nat :=
  index * 7919 * 104729 % (length + 1)

def insertAt (position : Nat) : Op := [.retain position, .insert "x"]

def orFail {α : Type} (value : Option α) : IO α :=
  match value with
  | some value => return value
  | none => throw (.userError "an edit was refused")

def submit (server : Document) (session : SessionId) (base : Revision) (op : Op) : IO Document :=
  match server.receive "doc" { author := "user", session, time := 0 } (.submit "doc" base { op }) with
  | (server, some { entry := some _, .. }) => return server
  | _ => throw (.userError "an edit was refused")

def bench (name text : String) : IO Unit := do
  IO.println s!"{name}: {text.length} characters, {text.utf8ByteSize} bytes"
  let document ← measure "read the text into a document" 5 (Text.ofString "") fun _ _ =>
    return .ofString text
  let _ ← measure "insert a character" 20000 document fun index text =>
    orFail (Op.apply (insertAt (place index text.length)) text)
  let _ ← measure "delete a character" 20000 document fun index text =>
    orFail (Op.apply [.retain (place index (text.length - 1)), .delete 1] text)

  IO.println "  on the server"
  let server ← measure "accept an edit, 100,000 times" 100000 (Document.ofText document)
    fun index server =>
      submit server "typist" server.revision (insertAt (place index server.text.length))
  let server ← measure "accept an edit made 100 revisions ago" 2000 server fun index server =>
    submit server s!"late {index}" (server.revision - 100)
      (insertAt (place index (server.text.length - 100)))
  let _ ← measure "read an old revision" 1000 document fun index _ =>
    orFail (server.textAt (index * 97))
  let _ ← measure "restore the revision from 1,000 edits ago" 20 server fun _ server =>
    return (server.restore "user" 0 (server.revision - 1000)).1
  let bytes ← measure "write a snapshot for a client that opens the file" 20 ByteArray.empty
    fun _ _ => return encode (ServerMessage.snapshot "doc" 1 document.toString [])

  IO.println "  in a client"
  let client : Client := { doc := "doc", user := "user", revision := 0, base := { text := document } }
  let _ ← measure "read a snapshot" 20 client fun _ _ => do
    match (decode bytes : Option ServerMessage) with
    | some (.snapshot doc revision text _) =>
      return { doc, user := "user", revision, base := { text := .ofString text } }
    | _ => throw (.userError "the snapshot changed on the way")
  let _ ← measure "type a character and hear that the server has it" 20000 client fun index client => do
    let { client, .. } ← orFail (client.edit { op := insertAt (place index client.text.length) })
    return (← orFail (client.receive (.accepted "doc" (client.revision + 1) "user" 0))).client
  let { client, .. } ← orFail (client.edit { op := insertAt 500 })
  let { client, .. } ← orFail (client.edit { op := insertAt 700 })
  let _ ← measure "take in someone's edit with two of its own pending" 20000 client fun index client => do
    let op := insertAt (place index (client.text.length - 2))
    return (← orFail (client.receive (.remote "doc" (client.revision + 1) op { author := "other", time := 0 }))).client

end CollabBench

def main (args : List String) : IO UInt32 := do
  let length := (args[0]?.bind String.toNat?).getD 1000000
  CollabBench.bench "English" <| CollabBench.sample length
    "The \\emph{energy} is $E = mc^2$, as shown in \\cite{einstein}.\n"
  CollabBench.bench "French" <| CollabBench.sample length
    "Où l'\\emph{énergie} vaut $E = mc^2$, même à l'arrêt.\n"
  return 0

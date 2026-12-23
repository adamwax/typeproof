import Collab.Document.Variant
import Tests.Collab.Random

/-! Texts that lack some of the edits which have led to them. -/

namespace CollabTests

open Collab

/-- A character of some text, with the edit that has brought it and those that have taken it away. -/
private structure Trace where
  char : Char
  brought : Revision
  gone : List Revision := []

private def Trace.isIn (trace : Trace) (has : Revision → Bool) : Bool := has trace.brought && !trace.gone.any has

/-- What an edit does to all characters that there have ever been. Those that are gone by then stay where they are. -/
private partial def follow (revision : Revision) : Op → List Trace → List Trace
  | [], rest => rest
  | .insert text :: op, rest => text.toList.map (fun char => { char, brought := revision }) ++ follow revision op rest
  | .retain 0 :: op, rest | .delete 0 :: op, rest => follow revision op rest
  | _, [] => []
  | step :: op, trace :: rest =>
    match trace.gone, step with
    | [], .delete (count + 1) => { trace with gone := [revision] } :: follow revision (.delete count :: op) rest
    | [], .retain (count + 1) => trace :: follow revision (.retain count :: op) rest
    | _, _ => trace :: follow revision (step :: op) rest

/-- Leaves random edits out of random texts. No character comes twice, so it is clear which of them there have to be. -/
def variants (runs : Nat) : IO Bool := do
  let char (index : Nat) : Char := .ofNat (0x4E00 + index)
  for run in [0:runs] do
    let gen := mkStdGen (run + 1)
    let made : Gen (Document × List Trace × Variant) := do
      let length ← below 12
      let mut next := length
      let mut traces := (List.range length).map fun index => ({ char := char index, brought := 0 } : Trace)
      let mut doc : Document := .ofText (.ofString (.ofList (traces.map (·.char))))
      for _ in [0:← below 14] do
        let mut op := []
        for step in ← randomOp doc.text.length do
          match step with
          | .insert text =>
            op := op ++ [.insert (.ofList ((List.range text.length).map (char <| next + ·)))]
            next := next + text.length
          | step => op := op ++ [step]
        let (after, _) := doc.submit { author := "ada", session := "", time := 0 } doc.revision op
        doc := after
        traces := follow doc.revision op traces
      let mut lacks := []
      for index in [0:doc.revision] do
        if (← below 3) == 0 then lacks := lacks ++ [index + 1]
      return (doc, traces, { revision := doc.revision, lacks })
    let ((doc, traces, whole), _) := made.run gen
    for variant in [whole, whole.trim] do
      let fail (what : String) : IO Bool := do
        IO.eprintln s!"FAILED variant {run + 1}: {what} of {repr variant}, after {doc.log.toList.map (·.op) |> repr}"
        return false
      let some (text, missing, own) := doc.read variant 0 | return ← fail "nothing came"
      let sorted (chars : List Char) : List Char := chars.mergeSort (·.toNat ≤ ·.toNat)
      let expected := (traces.filter (·.isIn whole.has)).map (·.char)
      unless sorted text.toString.toList == sorted expected do return ← fail s!"it has {text} and not {String.ofList expected}"
      unless missing.apply text == doc.textAt variant.revision do return ← fail s!"{repr missing} does not lead back"
      let edits := placed own
      unless edits.map (·.revision) == (List.range' 1 variant.revision).filter variant.has do
        return ← fail s!"its edits are {edits.map (·.revision)}"
      for { revision, spans, .. } in edits do
        let brought := (traces.filter fun trace => trace.brought == revision && trace.isIn whole.has).map (·.char)
        let shown := spans.flatMap fun span => (text.slice span).toList
        unless brought.all shown.contains do return ← fail s!"edit {revision} is not at {repr spans}"
  IO.println s!"variants: {runs} have what they should"
  return true

end CollabTests

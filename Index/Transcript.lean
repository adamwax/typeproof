import Bib.Characters

/-!
# What makeindex says

A run is reported in a transcript, the `.ilg` file, and on the terminal. Complaints about single entries go only into the
transcript.
-/

namespace Index

open scoped Bib

/-- The pieces of a message. -/
abbrev Message := List ByteArray

/-- Fails with what is wrong. -/
def refuse {α : Type} {m : Type → Type} [MonadExceptOf Message m] (reason : Message) : m α := throwThe Message reason

structure Transcript where
  log : ByteArray := .empty
  terminal : ByteArray := .empty
  /-- Whether something went well since the last complaint. The next one then starts on a new line. -/
  hasProgress : Bool := true

abbrev IndexM := StateM Transcript

/-- Writes to the transcript only. -/
def log (pieces : Message) : IndexM Unit :=
  modify fun state => { state with log := pieces.foldl (· ++ ·) state.log }

/-- Writes to the transcript and the terminal. -/
def say (pieces : Message) : IndexM Unit := do
  log pieces
  modify fun state => { state with terminal := pieces.foldl (· ++ ·) state.terminal }

/-- Shows a dot for the first of every so many steps, and notes that the step went well. -/
def progress (step interval : Nat) : IndexM Unit := do
  if step % interval == 0 then say ["."]
  modify ({ · with hasProgress := true })

/-- Reports a mistake. The first line says where it is. -/
def complain (place message : Message) : IndexM Unit := do
  if (← get).hasProgress then log ["\n"]
  modify ({ · with hasProgress := false })
  log place
  log [":\n   -- "]
  log message

end Index

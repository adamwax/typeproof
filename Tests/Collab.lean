import Tests.Collab.Comments
import Tests.Collab.FileTree
import Tests.Collab.History
import Tests.Collab.Messages
import Tests.Collab.Simulation
import Tests.Collab.Suggestions
import Tests.Collab.Takeback
import Tests.Collab.Variants

/-- Run with `lake exe test-collab [runs] [events]`, where `events` is the length of a simulation. -/
def main (args : List String) : IO UInt32 := do
  let number (index default : Nat) := (args[index]?.bind String.toNat?).getD default
  let passed := [
    ← CollabTests.simulations (number 0 300) (number 1 600),
    ← CollabTests.messages 3000,
    ← CollabTests.fileTrees 200 200,
    ← CollabTests.checkHistories,
    ← CollabTests.variants 20000,
    ← CollabTests.Comments.check,
    ← CollabTests.Suggestions.check,
    ← CollabTests.Takeback.check 20000]
  return if passed.all id then 0 else 1

import Packages.Dictionaries
import Spell.English
import Spell.Suggest
import Std.Sync.Mutex
import Store.Notes

/-!
The dictionaries that people write with at the moment. One takes tens of megabytes and up to a few seconds to read, so it stays
as long as someone needs it now and then.
-/

namespace Net

open Spell (Dictionary)

/-- A dictionary that someone has asked for. -/
private structure Loaded where
  /-- Has the dictionary in the end, or `none` if there is none. -/
  dictionary : Task (Option Dictionary)
  /-- When someone asked for it first and last, in milliseconds. -/
  first : Nat
  last : Nat

/-- Answers questions about words. -/
structure Speller where
  private mk ::
  private dictionaries : Packages.Dictionaries
  private loaded : Std.Mutex (Std.HashMap String Loaded)
  /-- Whoever reads a dictionary holds this, so that many at once do not take all memory. -/
  private reading : Std.BaseMutex

namespace Speller

def new (dictionaries : Packages.Dictionaries) : BaseIO Speller :=
  return { dictionaries, loaded := ← Std.Mutex.new ∅, reading := ← Std.BaseMutex.new }

/-- How many dictionaries stay at most. -/
private def mostLoaded : Nat := 8

/-- How long a dictionary stays that nobody asks for, in milliseconds. -/
private def patience : Nat := 10 * 60 * 1000

/-- How long it takes until a dictionary that could not be had is tried again, in milliseconds. -/
private def pause : Nat := 60 * 1000

private def load (speller : Speller) (language : String) : BaseIO (Option Dictionary) := do
  let read : IO (Option Dictionary) := do
    let some (affixes, words) ← speller.dictionaries.read? language | return none
    speller.reading.lock
    try return some (← IO.ofExcept (Dictionary.forScientists language affixes words))
    finally speller.reading.unlock
  match ← read.toBaseIO with
  | .ok dictionary? => return dictionary?
  | .error error =>
    Store.note s!"there is no dictionary for {language}: {error}"
    return none

/-- Whether a dictionary does not have to be read again. -/
private def isCurrent (loaded : Loaded) (now : Nat) : BaseIO Bool := do
  let isMissing := (← IO.hasFinished loaded.dictionary) && loaded.dictionary.get.isNone
  return now < if isMissing then loaded.first + pause else loaded.last + patience

/-- The dictionary for a language, which may still have to be read or even downloaded. -/
private def dictionary (speller : Speller) (language : String) : BaseIO (Task (Option Dictionary)) := do
  let now ← IO.monoMsNow
  speller.loaded.atomically do
    let mut others := #[]
    let mut known? := none
    for (name, loaded) in ← get do
      if ← isCurrent loaded now then
        if name == language then known? := some loaded else others := others.push (name, loaded)
    let loaded ← match known? with
      | some known => pure { known with last := now }
      | none =>
        let dictionary ← BaseIO.asTask (prio := .dedicated) (speller.load language)
        pure { dictionary, first := now, last := now }
    let latest := (others.qsort fun (_, one) (_, other) => one.last > other.last).take (mostLoaded - 1)
    set (Std.HashMap.ofList ((language, loaded) :: latest.toList))
    return loaded.dictionary

/-- What the dictionaries for a language are called. English is American or British as long as nobody says which of them. -/
private def namesOf (language : String) : List String :=
  if language == "en" then ["en_US", "en_GB"] else [language]

/-- Answers a question with the dictionaries for a language, once `before` is done. There can be none. This returns at once. -/
def ask (speller : Speller) (language : String) (before : Task Unit) (answer : List Dictionary → BaseIO Unit) :
    BaseIO (Task Unit) := do
  let dictionaries ← (namesOf language).mapM speller.dictionary
  BaseIO.bindTask before fun _ => BaseIO.mapTasks (prio := .dedicated) (fun found => answer (found.filterMap id)) dictionaries

end Speller

end Net

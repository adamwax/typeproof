import Collab.Index
import Collab.Message
import Latex.Common
import Latex.Letters
import Latex.Meaning
import Std.Data.HashSet
import Web.Highlight
import Web.References

/-! What a project has that can be offered while someone types. -/

namespace Web

open Collab (DocId FileIndex Revision)
open Latex (folded)
open Highlight (Language)
open Std (HashMap HashSet)

/-- Something that can take the place of the word that is being typed. -/
structure Offer where
  name : String
  /-- What is typed after a command. -/
  arguments : String := ""
  /-- What tells it from others, such as the title of a book. -/
  detail : String := ""
  /-- What the typed words are looked for in, in small letters and without accents. It starts with the name. -/
  searched : String
  /-- The file that it is in, and on which line. -/
  place : Option (DocId × Nat) := none
deriving BEq, Repr, Inhabited

namespace Offer

def ofCommand (command : Latex.Command) : Offer :=
  let { name, arguments, prints } := command
  if command.isEnvironment then
    let name := ((name.drop "\\begin{".length).dropEnd 1).copy
    { name, arguments, searched := name.toLower }
  else { name, arguments, detail := prints, searched := (name.drop 1).copy.toLower }

/-- An offer that is written as it is called. -/
def named (name : String) (detail : String := "") : Offer :=
  { name, detail, searched := folded (if detail.isEmpty then name else s!"{name} {detail}") }

/-- How many arguments cannot be left out. -/
def needed (offer : Offer) : Nat := (offer.arguments.splitOn "{}").length - 1

end Offer

/-- What a file has, ready to be offered. -/
structure FileOffers where
  revision : Revision
  index : FileIndex
  labels : Thunk (Array Offer) := .pure #[]
  publications : Array Offer
  commands : Array Latex.Command
deriving Inhabited

namespace FileOffers

/-- Puts together what is known of something. -/
private def described (parts : List String) (mark : String := " · ") : String :=
  mark.intercalate (parts.filter (!·.isEmpty))

def of (revision : Revision) (index : FileIndex) : FileOffers where
  revision
  index
  publications := (index.publications.map fun { key, author, title, year } =>
    .named key (described [described [author, year] " ", title])).toArray
  commands := (index.commands.map .ofLine).toArray

/-- Says in the titles of the labels what the commands stand for that people here have defined. Formulas stay source. -/
def explain (file : FileOffers) (doc : DocId) (meanings : Latex.Meanings) : FileOffers :=
  { file with labels := .mk fun _ => (file.index.labels.map fun { name, kind, title, line } =>
      let isPlain := kind == "equation" || !title.contains '\\'
      let title := if isPlain then title else Latex.shortened (Latex.readableWith meanings title)
      { Offer.named name (described [kind.capitalize, title]) with place := some (doc, line) }).toArray }

end FileOffers

/-- Commands, or environments. Those that people here use or know come before all others. -/
structure Shelf where
  familiar : Array Offer := #[]
  others : Array Offer := #[]
deriving Inhabited

/-- What can be offered while someone types in a project. -/
structure Vocabulary where
  /-- The commands that the document had when it was last compiled. Common ones have to do until then. -/
  compiled : Option (Array Latex.Command) := none
  indexes : HashMap DocId FileOffers := {}
  /-- What the commands stand for that the files define. -/
  meanings : Latex.Meanings := {}
  /-- Every file of the project with its path, in the order of the paths. -/
  paths : Thunk (Array (DocId × String)) := .pure #[]
  commands : Shelf := {}
  environments : Shelf := {}
deriving Inhabited

namespace Vocabulary

private def byName (commands : Array Latex.Command) : HashMap String Latex.Command :=
  commands.foldl (init := {}) fun all command => all.insert command.name command

private def uses (vocabulary : Vocabulary) : HashMap String Nat :=
  vocabulary.indexes.fold (init := {}) fun uses _ file =>
    file.index.uses.foldl (init := uses) fun uses (name, count) => uses.alter name fun sum => some (sum.getD 0 + count)

/-- Leaves out the commands that came before in the list. -/
private def withoutRepeats (commands : Array Latex.Command) : Array Latex.Command :=
  (commands.foldl (init := (#[], ({} : HashSet String))) fun (all, names) command =>
    if names.contains command.name then (all, names) else (all.push command, names.insert command.name)).1

private def shelve (familiar others missing : Array Latex.Command) (isEnvironment : Bool) : Shelf :=
  let offers (commands : Array Latex.Command) : Array Offer :=
    (commands.filter (·.isEnvironment == isEnvironment)).map .ofCommand
  let others := offers others
  { familiar := offers familiar
    others := (if isEnvironment then others.qsort (·.name < ·.name) else others) ++ offers missing }

/-- Puts the commands in order again: first those that are used the most, and of the others those that people here have
defined. Common ones that the document lacks come last, because it may have got a package since it was compiled. For common
commands, the engine lists more arguments than people write. -/
private def arrange (vocabulary : Vocabulary) : Vocabulary :=
  let compiled := vocabulary.compiled.getD Latex.common
  let (uses, there) := (vocabulary.uses, byName compiled)
  let own := vocabulary.indexes.fold (init := #[]) fun own _ file =>
    own ++ file.commands.map fun command => there.getD command.name command
  let (common, missing) := Latex.common.partition (there.contains ·.name)
  let familiar := withoutRepeats (own ++ common ++ compiled.filter (uses.contains ·.name))
  let ranked := familiar.mapIdx fun rank command => (uses.getD command.name 0, rank, command)
  let ranked := ranked.qsort fun (uses, rank, _) (otherUses, otherRank, _) =>
    otherUses < uses || uses == otherUses && rank < otherRank
  let isFamiliar := byName familiar
  let others := compiled.filter (!isFamiliar.contains ·.name)
  let missing := missing.filter (!isFamiliar.contains ·.name)
  let familiar := ranked.map (·.2.2)
  let shelve := shelve familiar others missing
  { vocabulary with commands := shelve false, environments := shelve true }

/-- Gathers what the commands stand for that the files define. -/
private def explain (vocabulary : Vocabulary) : Vocabulary :=
  let meanings := vocabulary.indexes.fold (init := {}) fun meanings _ file =>
    file.index.meanings.foldl (init := meanings) fun meanings meaning => meanings.insert meaning.name meaning
  { vocabulary with meanings, indexes := vocabulary.indexes.map fun doc file => file.explain doc meanings }

/-- What can be offered before the server has said anything. -/
def start : Vocabulary := arrange {}

/-- Takes over what the server says about some files. -/
def learn (vocabulary : Vocabulary) (files : List (DocId × Revision × FileIndex)) : Vocabulary :=
  if files.isEmpty then vocabulary
  else
    let indexes := files.foldl (init := vocabulary.indexes) fun known (doc, revision, index) =>
      known.insert doc (.of revision index)
    { vocabulary with indexes }.explain.arrange

/-- Takes over the list of commands that the last compile left. Its first line is not one of them. -/
def withCommands (vocabulary : Vocabulary) (list : String) : Vocabulary :=
  let lines := ((list.splitOn "\n").drop 1).filter (!·.isEmpty)
  { vocabulary with compiled := some (lines.map Latex.Command.ofLine).toArray }.arrange

/-- Whether the document may lack a command, going by what it had when it was last compiled. -/
def mayLack (vocabulary : Vocabulary) (name : String) : Bool :=
  vocabulary.compiled.all fun commands => !commands.any (·.name == name)

/-- Forgets the files for which `isThere` does not hold. -/
def keep (vocabulary : Vocabulary) (isThere : DocId → Bool) : Vocabulary :=
  if vocabulary.indexes.all fun doc _ => isThere doc then vocabulary
  else { vocabulary with indexes := vocabulary.indexes.filter fun doc _ => isThere doc }.explain.arrange

/-- What the files have, in the order of their paths. -/
private def inOrder (vocabulary : Vocabulary) : Array (DocId × FileOffers) :=
  vocabulary.paths.get.filterMap fun (doc, _) => (vocabulary.indexes[doc]?).map (doc, ·)

def publications (vocabulary : Vocabulary) : Array Offer :=
  vocabulary.inOrder.flatMap (·.2.publications)

/-- The entries of the project's databases that fit best to what a list of references says: the database of the best one, and
the keys of all that are there. -/
def entriesFor? (vocabulary : Vocabulary) (quote : Quote) : Option (DocId × Array String) := do
  let databases := vocabulary.paths.get.filter fun (_, path) => Language.ofPath path == .bib
  let entries := databases.flatMap fun (doc, _) => ((vocabulary.indexes[doc]?).elim #[] (·.publications)).map (doc, ·)
  let words := entries.map fun (_, { searched, .. }) => (searched.splitToList (!PageText.isWordly ·)).toArray.filter (!·.isEmpty)
  let best := (quote.best words 10).filterMap (entries[·]?)
  let (doc, _) ← best[0]?
  return (doc, (best.filter (·.1 == doc)).map (·.2.name))

/-- The labels of the project. Those of the file `doc` come first, and of these the ones that are closest to `line`. -/
def labels (vocabulary : Vocabulary) (doc : DocId) (line : Nat) : Array Offer :=
  let distance (offer : Offer) : Nat := match offer.place with
    | some (_, other) => max line other - min line other
    | none => 0
  let here := ((vocabulary.indexes[doc]?).map (·.labels.get)).getD #[]
  vocabulary.inOrder.foldl (init := here.qsort (distance · < distance ·)) fun labels (other, file) =>
    if other == doc then labels else labels ++ file.labels.get

/-- The other files with one of these extensions, or all if there are none. The extension `dropped` is left out. -/
def files (vocabulary : Vocabulary) (doc : DocId) (extensions : List String) (dropped : String) : Array Offer :=
  vocabulary.paths.get.filterMap fun (other, path) => do
    let extension := ((path.splitOn ".").getLastD "").toLower
    guard (other != doc && (extensions.isEmpty || extensions.contains extension))
    return .named (if !dropped.isEmpty && dropped == extension then (path.dropEnd (dropped.length + 1)).copy else path)

/-- The files that are known, and as they were at which revision. -/
def known (vocabulary : Vocabulary) : List (DocId × Revision) :=
  vocabulary.indexes.toList.map fun (doc, file) => (doc, file.revision)

end Vocabulary

end Web

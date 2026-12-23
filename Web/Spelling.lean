import Collab.Message
import Latex.Languages
import Latex.Letters
import Latex.Prose
import Std.Data.HashMap

/-! What the page knows of the spelling in a project. The server has the dictionaries, and is asked once for every word. -/

namespace Web

open Collab (DocId)
open Latex (Word)
open Std (HashMap)

/-- What is known of a word. -/
inductive Verdict where
  /-- The server has been asked. -/
  | asked
  | right
  | wrong
deriving BEq, Inhabited

structure Spelling where
  /-- Whether the person wants to see what is wrong. -/
  isOn : Bool := true
  /-- The dictionary for each file that has words, once it is known what is in the files. -/
  dictionaries : Thunk (HashMap DocId String) := .pure {}
  /-- What each dictionary says about words. -/
  verdicts : HashMap String (HashMap String Verdict) := {}
  /-- For everything that is right because the project has learned a word, that word: as it is, with a capital at the start, and
  all in capitals. -/
  learned : HashMap String String := {}
  /-- Whether the words in view are looked at in a moment. -/
  isDue : Bool := false
deriving Inhabited

namespace Spelling

def verdict? (spelling : Spelling) (word : Word) : Option Verdict := do
  (← spelling.verdicts[word.dictionary]?)[word.text]?

/-- Takes in a word that the project has learned. -/
def learn (spelling : Spelling) (word : String) : Spelling :=
  let capitals := [(word.take 1).copy.map Latex.capital ++ word.drop 1, word.map Latex.capital]
  { spelling with learned := capitals.foldl (·.insertIfNew · word) (spelling.learned.insert word word) }

/-- The words that the project has learned, in no particular order. -/
def lessons (spelling : Spelling) : Array String :=
  spelling.learned.fold (init := #[]) fun words form word => if form == word then words.push word else words

/-- The learned word that makes another one right. Something short before or after it that an apostrophe sets apart, as in
`étale's` and `l'étale`, changes nothing. -/
def learned? (spelling : Spelling) (word : String) : Option String :=
  spelling.learned[word]? <|> do
    guard (word.contains '\'')
    let parts := word.splitOn "'"
    guard (parts.all fun part => part.length ≤ 2 || spelling.learned.contains part)
    parts.findSome? (spelling.learned[·]?)

/-- What the dictionaries do not have of a line in which `state` is open: words, or the parts of them between hyphens. With each
comes the word that the project has learned for it, if it has. `dictionary` is the one for the language of the whole file. -/
def unknownIn (spelling : Spelling) (dictionary text : String) (state : Highlight.State) : Array (Word × Option String) :=
  (Word.ofLine text state dictionary).foldl (init := #[]) fun unknown word =>
    if spelling.verdict? word != some .wrong then unknown
    else
      let parts := word.parts.filter (spelling.verdict? · == some .wrong)
      let learned := spelling.learned? word.text
      if learned.isSome || parts.isEmpty then unknown.push (word, learned)
      else unknown ++ parts.map fun part => (part, spelling.learned? part.text)

/-- What is wrong in such a line. -/
def wrongIn (spelling : Spelling) (dictionary text : String) (state : Highlight.State) : Array Word :=
  (spelling.unknownIn dictionary text state).filterMap fun (word, learned) => if learned.isNone then some word else none

private def note (spelling : Spelling) (dictionary : String) (words : List String) (verdict : Verdict) : Spelling :=
  let add (known : Option (HashMap String Verdict)) := some (words.foldl (·.insert · verdict) (known.getD {}))
  { spelling with verdicts := spelling.verdicts.alter dictionary add }

/-- Takes note of the words that the server has not been asked for yet, and lists them by their dictionaries. -/
def ask (spelling : Spelling) (words : Array Word) : Spelling × List (String × List String) :=
  let (spelling, unknown) := words.foldl (init := (spelling, #[])) fun known word =>
    (word :: word.parts).foldl (init := known) fun (spelling, unknown) word =>
      if (spelling.verdict? word).isSome then (spelling, unknown)
      else (spelling.note word.dictionary [word.text] .asked, unknown.push word)
  (spelling, (unknown.toList.map (·.dictionary)).eraseDups.map fun dictionary =>
    (dictionary, (unknown.toList.filter (·.dictionary == dictionary)).map (·.text)))

/-- Takes in which of some words are wrong. -/
def take (spelling : Spelling) (dictionary : String) (words wrong : List String) : Spelling :=
  (spelling.note dictionary words .right).note dictionary wrong .wrong

/-- Forgets what the server was asked and has not answered, because it will not do that any more. -/
def giveUp (spelling : Spelling) : Spelling :=
  { spelling with verdicts := spelling.verdicts.map fun _ words => words.filter fun _ verdict => verdict != .asked }

end Spelling

end Web

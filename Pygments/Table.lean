import Pygments.Regex.Machine
import Pygments.Token
import Std.Data.HashSet

/-!
# Tables of lexers

Most lexers of Pygments are lists of rules. The script `extract.py` has written them into a text, in which every line that is
no headline is a rule: a regular expression, what to do with a match, and which states come next. Only the part for one
lexer is read when that is needed.
-/

namespace Pygments

/-- Options of lexers by their names. The values are written as in Python. -/
abbrev Options := List (String × String)

/-- Whether an option is set. -/
def Options.isSet (options : Options) (name : String) (default : Bool := false) : Bool :=
  match (options.lookup name).map (·.toLower) with
  | some "1" | some "yes" | some "true" | some "on" => true
  | some "0" | some "no" | some "false" | some "off" => false
  | _ => default

/-- A lexer or a function, with options, and with the states that it starts in. -/
structure Call where
  name : String
  options : Options := []
  states : List String := []
deriving Inhabited

/-- What to do with a match. -/
inductive Action where
  | nothing
  | token (type : TokenType)
  /-- Something for each group. -/
  | groups (actions : List Action)
  /-- Another lexer goes over the text, or the same one if the name is `this`. -/
  | lexer (call : Call)
  /-- A function of the lexer does the rest. -/
  | function (call : Call)
deriving Inhabited

/-- What happens to the states after a match. The innermost one is that whose rules count. -/
inductive Move where
  | enter (state : String)
  /-- Enters the same state again. -/
  | again
  /-- Leaves so many states, but not the last one. -/
  | leave (count : Nat)

structure Rule where
  regex : Thunk Regex
  action : Action
  moves : List Move

/-- Gives some words another type once the rules are done. -/
structure Change where
  /-- The types that the words can have before. If there are none, it does not matter. -/
  types : List TokenType
  type : TokenType
  /-- The words. If there are none, it does not matter either. -/
  words : Thunk (Std.HashSet String)
  /-- The option that turns this off. -/
  option? : Option String

structure Rules where
  states : Std.HashMap String (Array Rule)
  changes : List Change
  /-- Whether the words of the changes are in lower case, whatever case they have in the code. -/
  hasLowerCase : Bool := false
  /-- Lists of words for the functions of the lexer. -/
  words : List (String × Thunk (Std.HashSet String)) := []
deriving Inhabited

inductive Table where
  | rules (rules : Rules)
  /-- The second lexer goes first. What it finds to be of a certain type is for the first one. -/
  | delegate (outer inner : Call) (type : TokenType)
  /-- There is a table for each value of an option. -/
  | variants (option default : String)
deriving Inhabited

/-! ## Reading -/

namespace Table

/-- Reads `name;option=value,state,state`. -/
private def readCall (text : String) : Call :=
  match text.splitOn "," with
  | [] => { name := "" }
  | head :: states =>
    match head.splitOn ";" with
    | [] => { name := "" }
    | name :: options =>
      let options := options.map fun option =>
        match option.splitOn "=" with
        | name :: value => (name, "=".intercalate value)
        | [] => (option, "")
      { name, options, states }

private def readSingle (text : String) : Action :=
  if text == "-" then .nothing
  else if text.startsWith ">" then .lexer (readCall (text.drop 1).copy)
  else if text.startsWith "!" then .function (readCall (text.drop 1).copy)
  else .token text

private def readAction (text : String) : Action :=
  if text.startsWith "(" then .groups (((text.drop 1).dropEnd 1).copy.splitOn " " |>.map readSingle) else readSingle text

private def readMove (text : String) : Move :=
  if text == "#push" then .again
  else if text == "#pop" then .leave 1
  else if text.startsWith "#pop:" then .leave ((text.drop 5).toNat?.getD 1)
  else .enter text

private def readFlags (letters : String) : Parser.Flags :=
  { ignoresCase := letters.contains 'i', isMultiline := letters.contains 'm', matchesAll := letters.contains 's' }

/-- An expression that never matches stands for one that cannot be read. -/
def readRegex (pattern : String) (flags : Parser.Flags) : Regex :=
  (Regex.parse pattern flags).toOption.getD (.ofExpression { expression := .either [], groups := 0, names := [] })

private def readRule (flags : Parser.Flags) (line : String) : Rule :=
  match line.splitOn "\t" with
  | pattern :: action :: moves =>
    { regex := .mk fun _ => readRegex pattern flags
      action := readAction action
      moves := (moves.flatMap (·.splitOn " ")).map readMove }
  | _ => { regex := .mk fun _ => readRegex line flags, action := .nothing, moves := [] }

private def readWords (line : String) : Thunk (Std.HashSet String) :=
  .mk fun _ => if line.isEmpty then {} else .ofList (line.splitOn "\t")

private def readChange (headline words : String) : Change :=
  match headline.splitOn " from" with
  | [new, old] =>
    let types := (old.splitOn " ").filter (!·.isEmpty)
    let words := readWords words
    match new.splitOn " " with
    | [type, option] => { types := types.map .mk, type, words, option? := option }
    | _ => { types := types.map .mk, type := new, words, option? := none }
  | _ => { types := [], type := "Text", words := .pure {}, option? := none }

/-- The parts of a table before its rules are read. -/
private structure Sections where
  /-- The lines of each state. -/
  states : Std.HashMap String (Array String) := {}
  changes : Array Change := #[]
  words : List (String × Thunk (Std.HashSet String)) := []

/-- Reads lines. Those that are no headlines belong to a state. -/
private def readSections (sections : Sections) (state : String) : List String → Sections
  | [] => sections
  | [line] => { sections with states := sections.states.modify state (·.push line) }
  | line :: next :: rest =>
    if let some headline := line.dropPrefix? "change " then
      readSections { sections with changes := sections.changes.push (readChange headline.copy next) } state rest
    else if let some name := line.dropPrefix? "words " then
      readSections { sections with words := (name.copy, readWords next) :: sections.words } state rest
    else if let some state := line.dropPrefix? "state " then
      readSections { sections with states := sections.states.insert state.copy #[] } state.copy (next :: rest)
    else readSections { sections with states := sections.states.modify state (·.push line) } state (next :: rest)

/-- The rules of a state with those of the states that it includes. What includes itself has only the rules before that. -/
private partial def expand (flags : Parser.Flags) (lines : Std.HashMap String (Array String)) (state : String)
    (done : Std.HashMap String (Array Rule)) : Std.HashMap String (Array Rule) :=
  if done.contains state then done else
  (lines.getD state #[]).foldl (init := done.insert state #[]) fun done line =>
    match line.dropPrefix? "include " with
    | some included =>
      let included := included.copy
      let done := expand flags lines included done
      done.modify state (· ++ done.getD included #[])
    | none => done.modify state (·.push (readRule flags line))

def read (text : String) : Table :=
  match text.splitOn "\n" with
  | [] => default
  | headline :: lines =>
    match headline.splitOn " " with
    | ["delegate", outer, inner, type] => .delegate (readCall outer) (readCall inner) type
    | ["variants", option, default] => .variants option default
    | _ =>
      let letters := (headline.dropPrefix "rules").copy
      let { states, changes, words } := readSections {} "" lines
      .rules {
        states := states.fold (init := {}) fun done state _ => expand (readFlags letters) states state done
        changes := changes.toList, hasLowerCase := letters.contains 'w', words }

end Table

/-! ## All tables -/

/-- Where a lexer's table is in the text with all of them, and what the language of the lexer is called. -/
structure Entry where
  name : String
  start : Nat
  length : Nat
  languages : List String
  mimeTypes : List String

private def entries : Thunk (Array Entry) := .mk fun _ =>
  ((include_str "Tables/index.txt").splitOn "\n").foldl (init := #[]) fun entries line =>
    match line.splitOn " " with
    | name :: start :: length :: names =>
      let (languages, mimeTypes) := names.span (· != ":")
      entries.push { name, start := start.toNat?.getD 0, length := length.toNat?.getD 0, languages, mimeTypes := mimeTypes.drop 1 }
    | _ => entries

/-- The table of a lexer, by the name that it has in Pygments. -/
def Table.load? (name : String) : Option Table := do
  let entry ← entries.get.find? (·.name == name)
  return read (String.Pos.Raw.extract (include_str "Tables/lexers.txt") ⟨entry.start⟩ ⟨entry.start + entry.length⟩)

/-- The name that the lexer for a language has in Pygments. -/
def lexerName? (language : String) : Option String :=
  (entries.get.find? (·.languages.contains language.toLower)).map (·.name)

def lexerForMimeType? (type : String) : Option String := (entries.get.find? (·.mimeTypes.contains type)).map (·.name)

end Pygments

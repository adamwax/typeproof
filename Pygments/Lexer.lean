import Pygments.Table

/-!
# Running lexers

A lexer goes through a text and knows in which states it is. The first rule of the innermost state that matches says what to
do. Where none does, a single character is an error, and the end of a line leads back to the state `root`.

Lexers call each other, so none of them knows how to run the others. `LexerM` has a function for that.
-/

namespace Pygments

/-- What all lexers share while they work on a text. -/
structure Shared where
  /-- How many more steps they can take. Without any left, the rest of the text stays as it is. -/
  fuel : Nat
  /-- The tables that have been read. -/
  tables : Std.HashMap String Table := {}

abbrev LexerM := ReaderT (Call → String → StateM Shared (Array Token)) (StateM Shared)

/-- Runs a lexer on a text. -/
def runLexer (call : Call) (text : String) : LexerM (Array Token) := do (← read) call text

abbrev Lexer := Options → (states : List String) → (text : String) → LexerM (Array Token)

/-- The table of a lexer. It is only read once. -/
def tableOf (name : String) : LexerM Table := do
  if let some table := (← get).tables[name]? then return table
  let table := (Table.load? name).getD default
  modify fun shared => { shared with tables := shared.tables.insert name table }
  return table

/-- An expression that is written down in a lexer, so it is known to be right. -/
def pattern (text : String) (flags : Parser.Flags := {}) : Thunk Regex := .mk fun _ => Table.readRegex text flags

/-- Matches an expression at a place in a text. -/
def matchAt? (regex : Thunk Regex) (text : String) (position : Nat := 0) : LexerM (Option Match) := do
  let shared ← get
  let (match?, fuel) := regex.get.matchAt text position shared.fuel
  set { shared with fuel }
  return match?

/-- All matches of an expression in a text, none of which overlap. -/
def matchesIn (regex : Thunk Regex) (text : String) : LexerM (Array Match) := do
  let mut found := #[]
  let mut position := 0
  for _ in [0:text.length + 1] do
    match ← matchAt? regex text position with
    | some m =>
      found := found.push m
      position := if m.stop > position then m.stop else (String.Pos.Raw.next text ⟨position⟩).byteIdx
    | none => position := (String.Pos.Raw.next text ⟨position⟩).byteIdx
    if position > text.utf8ByteSize then break
  return found

/-- A part of a text, between two places. -/
def textBetween (text : String) (start stop : Nat) : String := String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩

/-- Tokens for texts that follow each other. -/
def tokensOf (texts : List (TokenType × String)) (start : Nat := 0) : Array Token :=
  let (tokens, _) := texts.foldl (init := (#[], start)) fun (tokens, start) (type, text) =>
    (if text.isEmpty then tokens else tokens.push { start, type, text }, start + text.utf8ByteSize)
  tokens

/-- The characters that end a line in Python. Only some of its functions go by all of them. -/
def lineEnds : List Char := ['\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u0085', '\u2028', '\u2029']

/-- The lines of a text, each with the end that it has. -/
def linesOf (text : String) (ends : List Char := ['\n']) : List String :=
  (text.splitInclusive fun c => ends.contains c).toList.map (·.copy)

/-- One of the lists of words that a lexer's table has. -/
def wordsIn (lexer list : String) : LexerM (Std.HashSet String) := do
  let .rules { words, .. } ← tableOf lexer | return {}
  return (words.lookup list).elim {} (·.get)

/-- Whether a word is in one of these lists. -/
def isListed (lexer list word : String) : LexerM Bool := return (← wordsIn lexer list).contains word

/-! ## Rules -/

/-- Where a lexer is in its text. `σ` is what it has to remember besides its states. -/
structure Context (σ : Type) where
  text : String
  position : Nat := 0
  /-- The innermost state is the first. -/
  states : List String := ["root"]
  tokens : Array Token := #[]
  memory : σ

abbrev RuleM (σ : Type) := StateT (Context σ) LexerM

variable {σ : Type}

/-- Adds the text between two places as a token. -/
def emit (type : TokenType) (start stop : Nat) : RuleM σ Unit :=
  modify fun context =>
    { context with tokens := context.tokens.push { start, type, text := String.Pos.Raw.extract context.text ⟨start⟩ ⟨stop⟩ } }

/-- Adds the tokens of another text that starts at a place in this one. -/
def emitAll (tokens : Array Token) (start : Nat) : RuleM σ Unit :=
  modify fun context =>
    { context with tokens := tokens.foldl (init := context.tokens) fun all token => all.push { token with start := start + token.start } }

/-- Goes to a place in the text. -/
def goTo (position : Nat) : RuleM σ Unit := modify ({ · with position })

/-- Enters a state, whatever the rule does after that. -/
def enter (state : String) : RuleM σ Unit := modify fun context => { context with states := state :: context.states }

/-- Changes what the lexer has to remember. -/
def remember (change : σ → σ) : RuleM σ Unit := modify fun context => { context with memory := change context.memory }

/-- Where a group of a match is. One that has found nothing is empty, and at the end. -/
def Match.place (m : Match) (number : Nat) : Nat × Nat := (m.groups.get? number).getD (m.stop, m.stop)

/-- The text that a match, or one of its groups, has found. -/
def Match.text (m : Match) (number : Nat := 0) : RuleM σ String := do
  let (start, stop) := if number == 0 then (m.start, m.stop) else m.place number
  return textBetween (← get).text start stop

/-- Adds the first groups of a match as tokens. An empty one keeps those on both sides of it apart. -/
def emitGroups (types : List TokenType) (m : Match) (keepsEmpty := true) : RuleM σ Unit := do
  for type in types, number in [1:types.length + 1] do
    let (start, stop) := m.place number
    if keepsEmpty || start < stop then emit type start stop

/-- Goes over the text up to a place, as if nothing was after it. -/
def goUntil (stop : Nat) (go : RuleM σ Unit) : RuleM σ Unit := do
  let { text, .. } ← get
  modify ({ · with text := textBetween text 0 stop })
  go
  modify ({ · with text })

/-- Goes over a part of the text as over one of its own, and starts there in other states. The innermost one is the last. -/
def goWithin (start stop : Nat) (states : List String) (go : RuleM σ Unit) : RuleM σ Unit := do
  let outer ← get
  set { outer with text := textBetween outer.text start stop, position := 0, states := states.reverse, tokens := #[] }
  go
  let { tokens, memory, .. } ← get
  set { outer with memory }
  emitAll tokens start

/-- What the functions of a lexer do with a match. The first argument goes over all of the text that is left. -/
abbrev Functions (σ : Type) := (go : RuleM σ Unit) → Call → Match → RuleM σ Unit

/-- A lexer that has a table of rules. -/
structure Machine (σ : Type) where
  name : String
  options : Options := []
  rules : Rules
  function : Functions σ

namespace Machine

private def move (states : List String) : Move → List String
  | .enter state => state :: states
  | .again => states.head?.toList ++ states
  | .leave count => states.drop (min count (states.length - 1))

/-- The first rule that matches at a place in the text. -/
private def firstMatch (rules : Array Rule) (text : String) (position fuel : Nat) (index : Nat := 0) : Option (Rule × Match) × Nat :=
  if h : index < rules.size then
    match rules[index].regex.get.matchAt text position fuel with
    | (some m, fuel) => (some (rules[index], m), fuel)
    | (none, fuel) => firstMatch rules text position fuel (index + 1)
  else (none, fuel)

mutual

/-- Does with a match what a rule says. -/
private partial def act (machine : Machine σ) (action : Action) (m : Match) : RuleM σ Unit := do
  match action with
  | .nothing => return
  | .token type => emit type m.start m.stop
  | .groups actions =>
    for action in actions, number in [1:actions.length + 1] do
      let some (start, stop) := m.groups.get? number | continue
      match action with
      | .token type => if start < stop then emit type start stop
      | action => machine.act action { start, stop }
  | .lexer { name, options, states } =>
    let name := if name == "this" then machine.name else name
    let states := if states.isEmpty then ["root"] else states
    let tokens ← runLexer { name, options := machine.options ++ options, states } (← m.text)
    emitAll tokens m.start
  | .function call => machine.function machine.go call m

/-- Goes on to the end of the text. -/
partial def go (machine : Machine σ) : RuleM σ Unit := do
  let { text, position, states, .. } ← get
  let shared ← getThe Shared
  let rules := machine.rules.states.getD (states.headD "root") #[]
  let (found?, fuel) := firstMatch rules text position shared.fuel
  set { shared with fuel := fuel - 1 }
  if fuel <= 1 then
    if position < text.utf8ByteSize then emit "Text" position text.utf8ByteSize
    return
  match found? with
  | some (rule, m) =>
    goTo m.stop
    machine.act rule.action m
    modify fun context => { context with states := rule.moves.foldl move context.states }
  | none =>
    if position >= text.utf8ByteSize then return
    let c := String.Pos.Raw.get text ⟨position⟩
    if c == '\n' then modify ({ · with states := ["root"] })
    emit (if c == '\n' then "Text.Whitespace" else "Error") position (position + c.utf8Size)
    goTo (position + c.utf8Size)
  machine.go

end

end Machine

/-! ## Changes -/

/-- The type of a token after a list of changes. Only the first one counts that is for it. -/
def Rules.newType (rules : Rules) (options : Options) (token : Token) : TokenType :=
  let word := if rules.hasLowerCase then token.text.toLower else token.text
  let change? := rules.changes.find? fun change =>
    (change.types.isEmpty || change.types.contains token.type) && change.option?.all (options.isSet · true)
      && (change.words.get.isEmpty || change.words.get.contains word)
  (change?.map (·.type)).getD token.type

/-- The table of a lexer. If there are several, an option says which. -/
private def variantOf (name : String) (options : Options) : LexerM Table := do
  match ← tableOf name with
  | .variants option default => tableOf s!"{name}/{(options.lookup option).getD default}"
  | table => return table

/-- Replaces the tokens of a type by what a lexer makes of their texts. It gets these as if there was nothing between them. -/
def fill (tokens : Array Token) (type : TokenType) (lexer : Call) : LexerM (Array Token) := do
  let mut code := ""
  let mut insertions := #[]
  let mut inserted := #[]
  for token in tokens do
    if token.type == type then
      unless inserted.isEmpty do
        insertions := insertions.push (code.utf8ByteSize, inserted)
        inserted := #[]
      code := code ++ token.text
    else inserted := inserted.push token
  unless inserted.isEmpty do insertions := insertions.push (code.utf8ByteSize, inserted)
  return insertInto (← runLexer lexer code) insertions

/-- Runs a lexer that has a table. Its rules can have functions, which remember something. -/
def runTable (name : String) (options : Options) (states : List String) (text : String) (memory : σ) (function : Functions σ) :
    LexerM (Array Token) := do
  match ← variantOf name options with
  | .rules rules =>
    let ((), { tokens, .. }) ← { name, options, rules, function : Machine σ }.go.run { text, states := states.reverse, memory }
    return if rules.changes.isEmpty then tokens else tokens.map fun token => token.as (rules.newType options token)
  | .delegate outer inner type =>
    let start (call : Call) : Call := { call with options := options ++ call.options, states := ["root"] }
    fill (← runLexer (start inner) text) type (start outer)
  | .variants .. => return #[]

/-- A lexer that is nothing but its table. -/
def tableLexer (name : String) : Lexer := fun options states text =>
  runTable name options states text () fun _ _ m => emit "Text" m.start m.stop

end Pygments

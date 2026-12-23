import Pygments.Lexer

/-!
# Lexers with small functions

Their rules leave little to do, but they have to remember something, or look at a word.
-/

namespace Pygments

def bibTeX : Lexer := fun options states text =>
  runTable "BibTeXLexer" options states text "" fun _ { name, .. } m => do
    let bracket ← m.text
    if name == "open_brace_callback" then
      remember fun _ => bracket
      emit "Punctuation" m.start m.stop
    else
      let isWrong := [("{", ")"), ("(", "}")].contains ((← get).memory, bracket)
      emit (if isWrong then "Error" else "Punctuation") m.start m.stop

private def variableName : Thunk Regex := pattern r"(g?[afikSw])(\w+)$"

/-- The rules remember the opcodes that the program defines. -/
def csound : Lexer := fun options states text =>
  runTable "CsoundOrchestraLexer" options states text ([] : List String) fun _ call m => do
    if call.name == "opcode_name_callback" then
      let name ← m.text
      remember (name :: ·)
      return ← emit "Name.Function" m.start m.stop
    let name ← m.text 1
    let (start, stop) := m.place 1
    let isBuiltin ← isListed "CsoundOrchestraLexer" "opcodes" name
    let isOwn := (← get).memory.contains name
    if isBuiltin then emit "Name.Builtin" start stop
    else if isOwn then emit "Name.Function" start stop
    else if let some parts ← matchAt? variableName name then
      -- The first letters say what a variable is.
      let (_, middle) := parts.place 1
      emit "Keyword.Type" start (start + middle)
      emit "Name" (start + middle) stop
    else emit "Name" start stop
    if let some (colon, type) := m.groups.get? 2 then
      emit "Punctuation" colon type
      emit (if isBuiltin || isOwn then "Keyword.Type" else "Name") type m.stop

/-- In the format with columns, the code of a line is for the lexer of the free format. -/
def fixedFortran : Lexer := fun options states text =>
  runTable "FortranFixedLexer" options states text () fun _ _ m => do
    let tokens ← runLexer { name := "FortranLexer", states := ["root"] } ((← m.text) ++ "\n")
    for token in tokens do
      let text := token.text.replace "\n" ""
      unless text.isEmpty do emitAll #[{ token with text }] m.start

/-- The rules remember the states in front of each `#if`, because its other branches start in them again. -/
def haxe : Lexer := fun options states text =>
  runTable "HaxeLexer" options states text ([] : List (List String)) fun _ _ m => do
    emit "Comment.Preproc" m.start m.stop
    let { states, memory := before, .. } ← get
    match ← m.text 2 with
    | "if" =>
      remember (states :: ·)
      enter "preproc-expr"
    | "elseif" =>
      modify ({ · with states := before.headD states })
      enter "preproc-expr"
    | "else" => modify ({ · with states := before.headD states })
    | "end" => remember (·.drop 1)
    | _ => enter "preproc-error"

/-- What is between quotation marks is still code. -/
def maple : Lexer := fun options states text =>
  runTable "MapleLexer" options states text () fun go _ m => do
    let (start, stop) := m.place 2
    emit "Punctuation" m.start start
    goTo start
    goUntil stop go
    emit "Punctuation" stop m.stop
    goTo m.stop

def sml : Lexer := fun options states text =>
  runTable "SMLLexer" options states text () fun _ { name, .. } m => do
    let name' ← m.text 1
    let isWord ← isListed "SMLLexer" "words" name'
    let isSymbol ← isListed "SMLLexer" "symbols" name'
    let (start, stop) := m.place 1
    match name with
    | "long_id_callback" => emitGroups [if isWord then "Error" else "Name.Namespace", "Punctuation"] m
    | "end_id_callback" => emit (if isWord || isSymbol then "Error" else "Name") start stop
    | _ => emit (if isWord then "Keyword.Reserved" else if isSymbol then "Punctuation" else "Name") start stop

/-- The rules remember the characters around an escape, which programs can choose. -/
def snowball : Lexer := fun options states text =>
  runTable "SnowballLexer" options states text ('\'', '\'') fun _ { name, options, .. } m => do
    if name == "_stringescapes" then
      let (first, last) := (← m.text 3, ← m.text 5)
      remember fun (left, right) => (first.front?.getD left, last.front?.getD right)
      let types : List TokenType := [
        "Keyword.Reserved", "Text.Whitespace", "Literal.String.Escape", "Text.Whitespace", "Literal.String.Escape"]
      return ← emitGroups types m (keepsEmpty := false)
    let (left, right) := (← get).memory
    let string ← m.text
    -- The place behind the next such character, or the end.
    let after (c : Char) (start : Nat) : Nat :=
      start + min (textBetween string start string.utf8ByteSize |>.takeWhile (· != c)).utf8ByteSize (string.utf8ByteSize - start - 1) + 1
    let mut position := 0
    let mut isString := options.isSet "do_string_first"
    for _ in [0:string.length] do
      if position >= string.utf8ByteSize then break
      if isString then
        let stop := after left position
        let isEnd := stop == string.utf8ByteSize
        emit "Literal.String.Single" (m.start + position) (m.start + stop - 1)
        emit (if isEnd then "Literal.String.Single" else "Literal.String.Escape") (m.start + stop - 1) (m.start + stop)
        position := stop
        if isEnd then
          modify fun context => { context with states := context.states.drop 1 }
          break
      let stop := after right position
      emit "Literal.String.Escape" (m.start + position) (m.start + stop)
      position := stop
      isString := true
      unless (textBetween string (stop - 1) stop) == right.toString do
        modify fun context => { context with states := "escape" :: context.states.drop 1 }
        break

/-- A blob is preceded by its length. -/
def urbiscript : Lexer := fun options states text =>
  runTable "UrbiscriptLexer" options states text () fun _ _ m => do
    let (start, _) := m.place 2
    let blob := (textBetween text m.stop text.utf8ByteSize).take ((← m.text 3).toNat?.getD 0)
    let stop := m.stop + blob.utf8ByteSize
    emit "Literal.String" m.start start
    if textBetween text stop (stop + 1) == ")" then
      emit "Literal.String.Escape" start (stop + 1)
      goTo (stop + 1)
    else emit "Literal.String" start m.stop

def slash : Lexer := fun options states text =>
  runTable "SlashLanguageLexer" options states text () fun _ _ m => do
    modify fun context => if context.states[1]? == some "string" then { context with states := context.states.drop 1 } else context
    emit "Literal.String.Interpol" m.start m.stop

def dasm : Lexer := fun options states text =>
  runTable "Dasm16Lexer" options states text () fun _ _ m => do
    let isRegister ← isListed "Dasm16Lexer" "registers" (← m.text).toUpper
    emit (if isRegister then "Name.Variable" else "Name.Label") m.start m.stop

/-- A lexer for Scheme, or for something that has Scheme in it. -/
def scheme (name : String) : Lexer := fun options states text =>
  runTable name options states text () fun _ _ m => do
    emit (if (← m.text).contains '.' then "Literal.Number.Float" else "Literal.Number.Integer") m.start m.stop

def lilyPond : Lexer := fun options states text => do
  return (← scheme "LilyPondLexer" options states text).map fun (token : Token) =>
    if token.type == "Name.Builtin" then token.as "Name.Builtin.SchemeBuiltin" else token

end Pygments

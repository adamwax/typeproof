import Pygments.Lexer

/-!
# Lexers that look at their tokens again

What the rules find is only a start: a name can have parts, or be something else because of what is around it.
-/

namespace Pygments

/-- A lexer with a table, each of whose tokens becomes others. -/
private def refined (name : String) (refine : Token → LexerM (Array Token)) : Lexer := fun options states text => do
  return (← (← tableLexer name options states text).mapM refine).flatten

/-! ## Tokens one by one -/

/-- Names with dots between them. -/
private def dotted (names : List (TokenType × String)) (start : Nat) : Array Token :=
  tokensOf (names.intersperse ("Punctuation", ".")) start

/-- The rules take every name for a function of the library. -/
private def refineLua (token : Token) : LexerM (Array Token) := do
  if token.type != "Name.Builtin" || (← isListed "LuaLexer" "functions" token.text) then return #[token]
  return dotted ((token.text.splitOn ".").map ("Name", ·)) token.start

def lua : Lexer := refined "LuaLexer" refineLua

def moonScript : Lexer := refined "MoonScriptLexer" fun token => do
  return (← refineLua token).map fun (token : Token) =>
    if token.type == "Punctuation" && token.text == "." then token.as "Operator" else token

def luau : Lexer := refined "LuauLexer" fun token => do
  unless ["Name", "Name.Other"].contains token.type.name do return #[token]
  let names := token.text.splitOn "."
  let start (count : Nat) := ".".intercalate (names.take count)
  let count ← (List.range (names.length + 1)).reverse.findM? fun count => isListed "LuauLexer" "builtins" (start count)
  let builtin : List (TokenType × String) := count.elim [] fun count => [("Name.Builtin", start count)]
  let rest := names.drop (count.getD 0)
  let (first, last) : TokenType × TokenType := ("Name.Variable", if token.type == "Name" then "Name.Variable" else "Name.Function")
  return dotted (builtin ++ rest.dropLast.map (first, ·) ++ rest.getLast?.toList.map (last, ·)) token.start

/-- A label can be a declaration of an aspect. -/
def aspectJ : Lexer := refined "AspectJLexer" fun token => do
  if token.type != "Name.Label" || !(← isListed "AspectJLexer" "labels" token.text) then return #[token]
  return tokensOf [("Keyword", (token.text.dropEnd 1).copy), ("Operator", ":")] token.start

/-- Comments have the options of a job. -/
def slurm : Lexer := fun options states text => do
  return (← tableLexer "SlurmBashLexer" options states text).map fun (token : Token) =>
    if token.type == "Comment.Single" && token.text.contains "SBATCH" then token.as "Keyword.Pseudo" else token

/-- Python in templates of Cheetah, where names have a dollar sign in front. -/
def cheetahPython : Lexer := fun options _ text => do
  let tokens ← runLexer { name := "PythonLexer", options, states := ["root"] } text
  return tokens.map fun (token : Token) => if token.type == "Error" && token.text == "$" then token.as "Comment.Preproc" else token

/-! ## Tokens among others -/

private def isCode (token : Token) : Bool := !token.type.isIn "Comment" && !token.type.isIn "Text"

/-- In a loop over objects, such as `objectloop (a in b)`, the word `in` is a keyword. Elsewhere it is an operator. -/
def inform : Lexer := fun options states text => do
  let tokens ← tableLexer "Inform6Lexer" options states text
  let mut result := #[]
  let mut before : TokenType := "Text"
  for token in tokens, index in [0:tokens.size] do
    let isLoop := token.text == "in" && before == "Name.Variable" && (do
      let next ← (tokens.toSubarray (index + 1)).toArray.findIdx? isCode
      let second ← (tokens.toSubarray (index + next + 2)).toArray.find? isCode
      return second.text == ")") == some true
    result := result.push (if isLoop then token.as "Keyword" else token)
    if isCode token then before := token.type
  return result

/-- A template of Inform 6 starts in a state of its own. -/
def informTemplate : Lexer := fun options states =>
  tableLexer "Inform6TemplateLexer" options (if states == ["root"] then ["+i6t-root"] else states)

/-- What can be between the parts of a line for the preprocessor of TADS. -/
private def tadsBlank : String := r"(?:\\\n|[^\S\n]|(?://(?:[^\\\n]|\\+[\w\W])*$)|(?:/\*(?:[^*]|\*(?!/))*\*/))"

/-- A line for the preprocessor that goes on like this. -/
private def tadsLine (rest : String) : Thunk Regex := pattern s!"^{tadsBlank}*#{tadsBlank}*{rest}"

private def ifFalse : Thunk Regex := tadsLine <| r"if" ++ tadsBlank ++ r"+(0|nil)" ++ tadsBlank ++ r"*$\n?"
private def ifLine : Thunk Regex := tadsLine "if"
private def elseLine : Thunk Regex := tadsLine r"el(if|se)\b"
private def endLine : Thunk Regex := tadsLine r"endif\b"

/-- Code that is turned off with `#if 0` is a comment. -/
def tads : Lexer := fun options states text => do
  let mut result := #[]
  -- How many lines with `#if` are open, from the one that turns the code off.
  let mut depth := 0
  for token in ← tableLexer "Tads3Lexer" options states text do
    let isLine (regex : Thunk Regex) : LexerM Bool := return (← matchAt? regex token.text).isSome
    if token.type != "Comment.Preproc" then
      result := result.push (if depth == 0 then token else token.as "Comment")
      continue
    result := result.push token
    if depth == 0 then
      if ← isLine ifFalse then depth := 1
    else if ← pure (depth == 1) <&&> isLine elseLine then depth := 0
    else if ← isLine ifLine then depth := depth + 1
    else if ← isLine endLine then depth := depth - 1
  return result

/-! ## Shen -/

/-- What comes next in a program in Shen. -/
private inductive Expected where
  | anything
  /-- The name of what a word declares. -/
  | name (declaration : String)
  /-- The types of a function, if it has any. -/
  | signature
  /-- The rest of them. -/
  | types
  /-- The rules of a type. They go on up to the end of the text. -/
  | datatype

/-- Whether every word has a capital letter at its start, and only there. -/
private def isTitle (text : String) : Bool :=
  let (isTitle, hasWord, _) := text.foldl (init := (true, false, false)) fun (isTitle, hasWord, isInside) c =>
    if c.isUpper then (isTitle && !isInside, true, true) else if c.isLower then (isTitle && isInside, true, true)
    else (isTitle, hasWord, false)
  isTitle && hasWord

/-- In Shen, a word is something else behind a parenthesis, and a declaration says what the next words are. -/
def shen : Lexer := fun options states text => do
  let (literal, name) : TokenType × TokenType := ("Literal", "Name.Function")
  let mut result := #[]
  let mut expected := Expected.anything
  let mut isFirst := false
  let mut isDeclaration := false
  let mut isType := false
  for token in ← tableLexer "ShenLexer" options states text do
    let { text, .. } := token
    let mut type := token.type
    if isFirst && (type == literal || type == "Name.Variable") then
      let (isKeyword, isBuiltin) := (← isListed "ShenLexer" "keywords" text, ← isListed "ShenLexer" "builtins" text)
      type := if isKeyword then "Keyword" else if isBuiltin then "Name.Builtin" else name
    else if ← pure (type == literal) <&&> isListed "ShenLexer" "anywhere" text then type := "Name.Builtin"
    isFirst := text == "(" && type == "Punctuation"
    if ["Text", "Text.Whitespace", "Comment.Single", "Comment.Multiline"].contains type.name then
      result := result.push (token.as type)
      continue
    match expected with
    | .anything =>
      if ← pure (isDeclaration && type == "Keyword") <&&> isListed "ShenLexer" "declarations" text then expected := .name text
    | .name declaration =>
      if type == literal then
        type := if declaration == "datatype" then "Keyword.Type" else if declaration == "package" then "Name.Namespace" else name
      expected := if declaration == "datatype" then .datatype else if declaration == "define" then .signature else .anything
    | .signature =>
      let hasTypes := type == literal && text == "{"
      if hasTypes then type := "Punctuation"
      expected := if hasTypes then .types else .anything
    | .types =>
      if type == literal && text == "}" then
        type := "Punctuation"
        expected := .anything
      else if type == literal || type == name then type := if isTitle text then "Name.Variable" else "Keyword.Type"
    | .datatype =>
      if isType && type == literal then type := "Keyword.Type"
      isType := type == literal && text == ":"
    isDeclaration := expected matches .anything && text == "(" && type == "Punctuation"
    result := result.push (token.as type)
  return result

/-! ## Modula-2 -/

/-- The dialects of Modula-2. A comment such as `(*!m2pim*)` chooses one of them. -/
private def dialects : List String := ["m2pim", "m2iso", "m2r10", "objm2", "m2iso+aglet", "m2pim+gm2", "m2iso+p1", "m2iso+xds"]

/-- What a dialect makes of a token. All of them have the same rules, but not the same names, numbers and signs. -/
private def typeIn (dialect : String) (token : Token) : LexerM TokenType := do
  let { type, text, .. } := token
  let name := s!"Modula2Lexer/{dialect}"
  let isNew := ["m2r10", "objm2"].contains dialect
  let isOld := dialect != "unknown" && !isNew
  if type == "Name" then
    let .rules rules ← tableOf name | return type
    return rules.newType [] token
  let isWrong ← if type.isIn "Literal.Number" then
      let isPrefixed := text.contains '\'' || ["0b", "0x", "0u"].any (text.startsWith ·)
      let isSuffixed := type == "Literal.Number.Oct" || type == "Literal.Number.Hex" && text.contains 'H'
        || type == "Literal.Number.Float" && text.contains 'E'
      pure (isOld && isPrefixed || isNew && isSuffixed)
    else if type.isIn "Comment" then
      pure (isOld && type == "Comment.Single" || type == "Comment.Preproc" && text.startsWith "<*" && dialect.startsWith "m2pim")
    else isListed name "rejected" text
  if isWrong then return "Error"
  let isPragma := dialect == "unknown" || dialect.startsWith "m2pim"
  return if type == "Comment.Preproc" && text.startsWith "(*$" && !isPragma then "Comment.Multiline" else type

def modula2 : Lexer := fun options states text => do
  let mut dialect := "unknown"
  let mut result := #[]
  for token in ← tableLexer "Modula2Lexer" options states text do
    if dialect == "unknown" && token.type == "Comment.Special" then
      let tag? := (token.text.dropPrefix? "(*!").bind (·.dropSuffix? "*)")
      dialect := (tag?.map (·.copy)).filter dialects.contains |>.getD dialect
    result := result.push (token.as (← typeIn dialect token))
  return result

end Pygments

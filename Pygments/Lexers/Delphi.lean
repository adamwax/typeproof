import Pygments.Lexer

/-!
# Pascal

What a name is depends on what comes before it. The lexer for Delphi knows most dialects, and the one for Portugol is a small
relative of it.
-/

namespace Pygments

/-- What to remember of the code so far. -/
private structure Pascal where
  /-- Whether the head of a function, or a property, has started and not ended. -/
  inFunction : Bool := false
  inProperty : Bool := false
  /-- Whether the next name is that of a function, or of a property. -/
  namesFunction : Bool := false
  namesProperty : Bool := false
  /-- Whether names are labels until there is a semicolon. -/
  namesLabels : Bool := false
  labels : List String := []
  /-- How many brackets are open, of both kinds. -/
  round : Int := 0
  square : Int := 0

private abbrev PascalM := RuleM Pascal

private def bracket (m : Match) : PascalM Unit := do
  let text ← m.text
  emit "Punctuation" m.start m.stop
  remember fun memory =>
    let isCounted := memory.inFunction || memory.inProperty
    let count (opened closed : String) : Int := if !isCounted then 0 else if text == opened then 1 else if text == closed then -1 else 0
    { memory with namesFunction := false, round := memory.round + count "(" ")", square := memory.square + count "[" "]" }

/-- What a keyword of Delphi starts or ends. -/
private def startBlock (word : String) : PascalM Unit := do
  let isBlock ← isListed "DelphiLexer" "blocks" word
  remember fun memory =>
    if (memory.inFunction || memory.inProperty) && isBlock && memory.round <= 0 && memory.square <= 0 then
      { memory with inFunction := false, inProperty := false, round := 0, square := 0, labels := [] }
    else memory
  if ["label", "goto"].contains word then remember ({ · with namesLabels := true })
  if word == "asm" then enter "asm"
  if word == "property" then remember ({ · with inProperty := true, namesProperty := true })
  if ["procedure", "operator", "function", "constructor", "destructor"].contains word then
    remember ({ · with inFunction := true, namesFunction := true })

private def dotAhead : Thunk Regex := pattern r"\s*\."

/-- The type of a name in Delphi, in small letters. -/
private def delphiName (word : String) (stop : Nat) : PascalM TokenType := do
  let isListed := isListed "DelphiLexer" (word := word)
  if word == "result" then return "Name.Builtin.Pseudo"
  if ← isListed "keywords" then
    startBlock word
    return "Keyword"
  let { text, tokens, memory, .. } ← get
  if memory.inFunction && (← isListed "modifiers") then return "Keyword.Pseudo"
  if memory.inProperty && ["read", "write"].contains word then
    remember ({ · with namesFunction := true })
    return "Keyword.Pseudo"
  if memory.namesFunction then
    -- In front of a dot, there is the class of the function.
    if (← matchAt? dotAhead text stop).isSome then return "Name.Class"
    remember ({ · with namesFunction := false })
    return "Name.Function"
  if memory.namesProperty then
    remember ({ · with namesProperty := false })
    return "Name.Property"
  if memory.namesLabels then
    remember fun memory => { memory with labels := word :: memory.labels }
    return "Name.Label"
  if memory.labels.contains word then return "Name.Label"
  if ← isListed "types" then return "Keyword.Type"
  if ← isListed "directives" then return "Keyword.Pseudo"
  let last? := tokens.findRev? fun token => !token.text.all Char.isWhitespace
  if !last?.any (·.text == ".") && (← isListed "builtins") then return "Name.Builtin"
  return "Name"

/-- The type of a name in Portugol, in small letters. -/
private def portugolName (word : String) : PascalM TokenType := do
  let isListed := isListed "PortugolLexer" (word := word)
  if word == "result" then return "Name.Builtin.Pseudo"
  if ← isListed "keywords" then
    if ["funcao", "procedimento"].contains word then remember ({ · with namesFunction := true })
    return "Keyword"
  let { memory, .. } ← get
  if memory.namesFunction then
    remember fun memory => { memory with namesFunction := false, labels := word :: memory.labels }
    return "Name.Function"
  if memory.labels.contains word then return "Name.Label"
  return if ← isListed "types" then "Keyword.Type" else "Name"

def delphi : Lexer := fun options states text =>
  runTable "DelphiLexer" options states text ({} : Pascal) fun _ { name, .. } m => do
    let word := (← m.text).toLower
    match name with
    | "semicolon" =>
      emit "Operator" m.start m.stop
      remember ({ · with namesLabels := false })
    | "bracket" => bracket m
    | "asm" =>
      let isInstruction ← isListed "DelphiLexer" "instructions" word
      let isRegister ← isListed "DelphiLexer" "registers" word
      emit (if isInstruction then "Keyword" else if isRegister then "Name.Builtin" else "Name") m.start m.stop
    | _ => emit (← delphiName word m.stop) m.start m.stop

def portugol : Lexer := fun options states text =>
  runTable "PortugolLexer" options states text ({} : Pascal) fun _ { name, .. } m => do
    if name == "bracket" then bracket m else emit (← portugolName (← m.text).toLower) m.start m.stop

end Pygments

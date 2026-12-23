import Pygments.Lexer

/-!
# Typographical Number Theory

A line of this system, which is in Hofstadter's book "Gödel, Escher, Bach", has a number, a formula, and the rule that
proves it. If a formula is not well-formed, all of it is an error.
-/

namespace Pygments

/-- What reads a part of a line. If it fails, nothing has happened. -/
private abbrev TheoryM := StateT (Context Unit) (OptionT LexerM)

/-- Takes what an expression finds here as a token. -/
private def take (type : TokenType) (regex : Thunk Regex) : TheoryM Unit := do
  let { text, position, .. } ← get
  let some { start, stop, .. } ← matchAt? regex text position | failure
  modify fun context =>
    { context with position := stop, tokens := context.tokens.push { start, type, text := textBetween text start stop } }

private def has (part : TheoryM Unit) : TheoryM Bool := return (← optional part).isSome

private def number : TokenType := "Literal.Number.Integer"

private def blanks : TheoryM Unit := take "Text" (pattern r"[\t \v\n]+")
private def name : TheoryM Unit := take "Name.Variable" (pattern "[a-e]['′]*")

/-- Terms can be in each other, but only so deep. -/
private def term : (depth : Nat) → TheoryM Unit
  | 0 => failure
  | depth + 1 => do
    if ← has (take number (pattern "S+")) then term depth
    else if ← has (take "Punctuation" (pattern r"\(")) then
      term depth
      take "Operator" (pattern "[+.⋅*]")
      term depth
      take "Punctuation" (pattern r"\)")
    else take number (pattern "0") <|> name

private def formula : (depth : Nat) → TheoryM Unit
  | 0 => failure
  | depth + 1 => do
    if ← has (take "Operator" (pattern "[~!]+")) then formula depth
    else if ← has (take "Keyword.Declaration" (pattern "[AE∀∃]")) then
      name
      take "Punctuation" (pattern ":")
      formula depth
    else if ← has (take "Punctuation" (pattern "<")) then
      formula depth
      take "Operator" (pattern r"[⊃→\]&∧^|∨Vv]")
      formula depth
      take "Punctuation" (pattern ">")
    else
      term depth
      take "Operator" (pattern "=")
      term depth

private def ruleName : Thunk Regex := pattern (flags := { ignoresCase := true }) <|
  r"joining|separation|double-tilde|fantasy rule|carry[- ]over(?: of)?(?: line)? (?=[0-9])|detachment|contrapositive|De Morgan"
    ++ r"|switcheroo|specification|generalization|interchange|existence|symmetry|transitivity|add S|drop S|induction"
    ++ r"|axiom (?=[1-5])|premise|push|pop"

private def rule : TheoryM Unit := do
  take "Keyword" ruleName
  discard <| has (take number (pattern "(?<=axiom )[1-5]|(?<= )[0-9]+" { ignoresCase := true }))

/-- The lines that a rule speaks of. -/
private def reference : TheoryM Unit := do
  take "Punctuation" (pattern r"\(")
  discard <| has (take "Text" (pattern "[^0-9]+"))
  take number (pattern "[0-9]+(?:(?:, ?|,? and )[0-9]+)*")
  take "Punctuation" (pattern r"\)")

/-- The rest of a line is an error. -/
private def giveUp : TheoryM Unit := do
  discard <| has (take "Error" (pattern r"[^\n]+"))
  discard <| has blanks

private def line : TheoryM Unit := do
  if ← has (take number (pattern "[0-9]+")) then
    unless ← has blanks do return ← giveUp
  if ← has (take "Comment" (pattern r"\[[^\n\]]+\]")) then return ← giveUp
  discard <| has (take "Keyword" (pattern r"[\[\]]") <|> formula 300 <|> take "Error" (pattern r"[^\t \v\n]+"))
  unless ← has blanks do return ← giveUp
  unless ← has rule do return ← giveUp
  discard <| has blanks
  let { text, position, .. } ← get
  if textBetween text position (position + 1) == "(" then
    unless ← has reference do return ← giveUp
    discard <| has blanks

/-- Pygments loses the last rule of a text, unless there is a reference behind it. Here it stays. -/
def numberTheory : Lexer := fun _ _ text => do
  let lines : TheoryM Unit := do
    discard <| has blanks
    for _ in [0:text.length] do
      if (← get).position == text.utf8ByteSize then break
      line
  let context := ((← (lines.run { text, memory := () }).run).map (·.2)).getD { text, memory := () }
  return context.tokens ++ tokensOf [("Text", textBetween text context.position text.utf8ByteSize)] context.position

end Pygments

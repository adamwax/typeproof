import Pygments.Filter
import Pygments.Latex
import Pygments.Lexers

/-!
# From code to LaTeX

A lexer finds the tokens in a piece of code, filters change them, and LaTeX gets the result.
-/

namespace Pygments

/-- What a lexer does not get to see at both ends of the code. -/
inductive Margin where
  | nothing | lineEnds | blanks

/-- How to set a piece of code. -/
structure Highlighter where
  lexer : Call
  /-- Names that count as keywords, with their types. -/
  keywords : List (String × TokenType) := []
  margin : Margin := .lineEnds
  filters : List Filter := []
  format : Format := {}

/-! ## LaTeX in code -/

/-- Code that does not have its LaTeX anymore. -/
private structure Separated where
  code : String := ""
  /-- The LaTeX, with its places in the code. -/
  latex : Array (Nat × Array Token) := #[]

namespace Separated

private def addToken (separated : Separated) (type : TokenType) (text : String) : Separated :=
  let start := separated.code.utf8ByteSize
  { separated with latex := separated.latex.push (start, #[{ start, type, text }]) }

/-- Adds a piece of code in which LaTeX is between two characters. Without the second one, the first one is an error. -/
private def add (separated : Separated) (left right : Char) (text : String) : Separated :=
  let (separated, inside?) := text.foldl (init := (separated, none)) fun (separated, inside?) c =>
    match inside? with
    | some inside => if c == right then (separated.addToken "Escape" inside, none) else (separated, some (inside.push c))
    | none => if c == left then (separated, some "") else ({ separated with code := separated.code.push c }, none)
  inside?.elim separated fun inside =>
    (left.toString ++ inside).foldl (init := separated) fun separated c =>
      if c == left then separated.addToken "Error" left.toString else { separated with code := separated.code.push c }

/-- Takes the LaTeX out of the text of some tokens, except in strings and comments. -/
private def ofTokens (left right : Char) (tokens : Array Token) : Separated :=
  let (separated, code) := tokens.foldl (init := (({} : Separated), "")) fun (separated, code) { type, text, .. } =>
    if type.isIn "Comment" || type.isIn "Literal.String" then
      let separated := separated.add left right code
      ({ separated with code := separated.code ++ text }, "")
    else (separated, code ++ text)
  separated.add left right code

end Separated

/-- Runs a lexer on code that has LaTeX between two characters. -/
private def runAround (left right : Char) (run : String → StateM Shared (Array Token)) (code : String) :
    StateM Shared (Array Token) := do
  let { code, latex } := Separated.ofTokens left right (← run code)
  return insertInto (← run code) latex

/-! ## The whole way -/

/-- The code as lexers expect it: every line ends with `\n`, the last one too. -/
private def Margin.prepare (margin : Margin) (code : String) : String :=
  let code := ((code.dropPrefix "\ufeff").copy.replace "\r\n" "\n").replace "\r" "\n"
  let isOutside (c : Char) : Bool := match margin with
    | .nothing => false
    | .lineEnds => c == '\n'
    | .blanks => CharSet.space.contains c
  let code := ((code.dropWhile isOutside).dropEndWhile isOutside).copy
  if code.endsWith "\n" then code else code.push '\n'

/-- Lexers may take so many steps for a listing. It is more than they need, unless a rule tries again and again. -/
def fuelFor (code : String) : Nat := 20000000 + 2000 * code.utf8ByteSize

namespace Highlighter

/-- Finds the tokens. -/
private def tokens (highlighter : Highlighter) (code : String) : StateM Shared (Array Token) := do
  let tokens ← Pygments.run highlighter.lexer code
  if highlighter.keywords.isEmpty then return tokens
  return tokens.map fun token =>
    if token.type.name == "Name" then { token with type := (highlighter.keywords.lookup token.text).getD token.type } else token

/-- The LaTeX for a piece of code. As in Pygments, code with LaTeX in it has no filters, and always loses the empty lines at
both ends. -/
def run (highlighter : Highlighter) (code : String) : StateM Shared String := do
  let { margin, filters, format, .. } := highlighter
  match format.escapeInside? with
  | some (left, right) => return format.write (← runAround left right highlighter.tokens (Margin.lineEnds.prepare code))
  | none =>
    let tokens ← highlighter.tokens (margin.prepare code)
    return format.write (filters.foldl (fun tokens filter => filter tokens) tokens)

end Highlighter

end Pygments

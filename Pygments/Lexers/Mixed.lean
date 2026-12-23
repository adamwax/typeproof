import Pygments.Lexer

/-!
# Lines of two kinds

Some lines are for one lexer, and those between them for another one or none. The first lexer goes over its lines as if there
was nothing between them.
-/

namespace Pygments

/-- Runs a lexer on code from which lines have been taken, and puts these back. -/
private def runWithout (lexer : String) (options : Options) (code : String) (others : Array (Nat × Array Token)) :
    LexerM (Array Token) :=
  return insertInto (← runLexer { name := lexer, options, states := ["root"] } code) others

/-! ## Makefiles -/

private def makeDirective : Thunk Regex := pattern <|
  r"(?:\.\s*(include|undef|error|warning|if|else|elif|endif|for|endfor)"
    ++ r"|\s*(ifeq|ifneq|ifdef|ifndef|else|endif|-?include|define|endef|:|vpath)|\s*(if|else|endif))(?=\s)"

private def makeComment : Thunk Regex := pattern r"\s*@?#"

/-- A directive goes on in the next line after a backslash. -/
def makefile : Lexer := fun options _ text => do
  let mut code := ""
  let mut others := #[]
  let mut continues := false
  for line in linesOf text lineEnds do
    if continues || (← matchAt? makeDirective line).isSome then
      others := others.push (code.utf8ByteSize, tokensOf [("Comment.Preproc", line)])
      continues := line.trimAscii.endsWith "\\"
    else if (← matchAt? makeComment line).isSome then
      others := others.push (code.utf8ByteSize, tokensOf [("Comment", line)])
    else code := code ++ line
  runWithout "BaseMakefileLexer" options code others

/-! ## Literate languages -/

/-- The kinds of literate programs. In one, code has `>` in front of each line. In the other, it is between two lines in
LaTeX. -/
inductive LiterateStyle where
  | bird | latex

private def birdLine : Thunk Regex := pattern r"(>[ \t]*)(.*\n)"

private def splitBird (text : String) : LexerM (String × Array (Nat × Array Token)) := do
  let mut code := ""
  let mut others := #[]
  for line in linesOf text do
    let mark := ((← matchAt? birdLine line).bind (·.groups.get? 1)).elim 0 (·.2)
    let type : TokenType := if mark == 0 then "Text" else "Comment.Special"
    others := others.push (code.utf8ByteSize, tokensOf [(type, if mark == 0 then line else textBetween line 0 mark)])
    if mark > 0 then code := code ++ textBetween line mark line.utf8ByteSize
  return (code, others)

private def splitLatex (options : Options) (text : String) : LexerM (String × Array (Nat × Array Token)) := do
  let mut code := ""
  let mut latex := ""
  let mut others := #[]
  let mut isCode := false
  for line in linesOf text do
    let start := line.trimAsciiStart
    if isCode && !start.startsWith "\\end{code}" then
      code := code ++ line
      continue
    latex := latex ++ line
    if !isCode && start.startsWith "\\begin{code}" then
      others := others.push (code.utf8ByteSize, ← runLexer { name := "TexLexer", options, states := ["root"] } latex)
      latex := ""
      isCode := true
    else isCode := false
  return (code, others.push (code.utf8ByteSize, ← runLexer { name := "TexLexer", options, states := ["root"] } latex))

/-- A literate program. Without a style, the first character of the text tells which one it is. -/
def literate (lexer : String) (style? : Option LiterateStyle := none) : Lexer := fun options _ text => do
  let start := text.trimAsciiStart
  let style := style?.getD (if start.isEmpty || start.startsWith "%" || start.startsWith "\\" then .latex else .bird)
  let (code, others) ← match style with
    | .bird => splitBird text
    | .latex => splitLatex options text
  runWithout lexer options code others

end Pygments

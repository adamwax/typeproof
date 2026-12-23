import Pygments.Lexer

/-!
# Here-documents

Such a text starts in the line after the one that announces it, and ends with a line that has only its name. One line can
announce several of them.
-/

namespace Pygments

private structure HereDocument where
  name : String
  /-- Whether there can be blanks in front of the name in the last line. -/
  isIndented : Bool

/-- The rules remember what has been announced in this line. -/
private abbrev HereM := RuleM (List HereDocument)

/-- Goes over the lines of a text. Without a line that ends it, all of them are errors. Pygments goes over them a second time
then, so that they are in its result twice. -/
private def read (document : HereDocument) : HereM Unit := do
  let { text, position, .. } ← get
  let mut lines := #[]
  let mut start := position
  for line in linesOf (textBetween text position text.utf8ByteSize) do
    let stop := start + line.utf8ByteSize
    if (if document.isIndented then line.trimAscii else line.trimAsciiEnd) == document.name then
      lines.forM fun (start, stop) => emit "Literal.String.Heredoc" start stop
      emit "Literal.String.Delimiter" start stop
      return ← goTo stop
    lines := lines.push (start, stop)
    start := stop
  lines.forM fun (start, stop) => emit "Error" start stop
  goTo start

/-- Announces a text, goes over the rest of the line, and then over all texts that the line has announced. -/
private def announce (go : HereM Unit) (m : Match) : HereM Unit := do
  emitGroups ["Operator", "Literal.String.Heredoc", "Literal.String.Delimiter", "Literal.String.Heredoc"] m
  let before := (← get).memory
  let isIndented := ["<<-", "<<~"].contains (← m.text 1)
  let announced := { name := ← m.text 3, isIndented }
  remember (· ++ [announced])
  let (start, stop) := m.place 5
  goTo start
  if before.length < 99 then goUntil stop go else emit "Literal.String.Heredoc" start stop
  goTo m.stop
  if before.isEmpty then
    (← get).memory.forM read
    remember fun _ => []

/-- Goes over a text in which there can be code. The states are for the part between its ends. -/
private def interpolate (options : Options) (type : TokenType) (state : String) (m : Match) : HereM Unit := do
  let (start, stop) := m.place 3
  emit type m.start start
  emitAll (← runLexer { name := "RubyLexer", options, states := [state] } (← m.text 3)) start
  emit type stop m.stop

def ruby : Lexer := fun options states text =>
  runTable "RubyLexer" options states text [] fun go { name, .. } m =>
    match name with
    | "heredoc_callback" => announce go m
    | "intp_regex_callback" => interpolate options "Literal.String.Regex" "interpolated-regex" m
    | _ => interpolate options "Literal.String.Other" "interpolated-string" m

def crystal : Lexer := fun options states text =>
  runTable "CrystalLexer" options states text [] fun go _ m => announce go m

def terraform : Lexer := fun options states text =>
  runTable "TerraformLexer" options states text [] fun _ _ m => do
    emitGroups ["Operator", "Literal.String.Delimiter", "Literal.String.Heredoc"] m
    read { name := ← m.text 2, isIndented := true }

end Pygments

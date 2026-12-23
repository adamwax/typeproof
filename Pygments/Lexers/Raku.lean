import Pygments.Lexer

/-! # Raku, which was Perl 6 once. Its texts can be between any characters, even several of them. -/

namespace Pygments

/-- The rules remember how many braces are open in code inside of a pattern. -/
private abbrev RakuM := RuleM Nat

/-- Where a text is in another one, from a place on. -/
private def find? (text part : String) (start : Nat) : Option Nat :=
  ((textBetween text start text.utf8ByteSize).find? part).map (start + ·.offset.byteIdx)

/-- Where a part ends that starts with some brackets, which can be in it again. Without an end, it is all of the text. -/
private def closing (text opened closed : String) (start : Nat) : Nat := Id.run do
  let mut depth := 1
  let mut position := start
  for _ in [0:text.utf8ByteSize] do
    let some close := find? text closed (position + opened.utf8ByteSize) | break
    match find? text opened (position + opened.utf8ByteSize) with
    | some more =>
      if more < close then
        depth := depth + 1
        position := more
        continue
    | none => pure ()
    depth := depth - 1
    position := close
    if depth == 0 then return close
  return text.utf8ByteSize

private def blank : Thunk Regex := pattern r"\s*"

/-- The end of a here-document, which starts after its name. A line ends it that has only the name. -/
private def documentEnd (text name : String) (start : Nat) : Nat := Id.run do
  let mut position := start
  for line in linesOf (textBetween text start text.utf8ByteSize) do
    if line.trimAscii == name.trimAscii && !name.isEmpty then return position + (line.dropSuffix "\n").utf8ByteSize
    position := position + line.utf8ByteSize
  return text.utf8ByteSize

/-- A text between brackets, or between other characters. -/
private def bracketed (type : TokenType) (m : Match) : RakuM Unit := do
  let { text, .. } ← get
  -- The rules with adverbs have them in front of the brackets.
  let group := if (m.groups.get? 3).isSome then 2 else 1
  let (start, stop) := m.place group
  let opened := textBetween text start stop
  let first := opened.front?.getD ' '
  let pair? := (← wordsIn "Perl6Lexer" "brackets").toList.find? (·.front? == some first)
  let stop := match pair? with
    | some pair => closing text opened ("".pushn (pair.back?.getD ' ') opened.length) start
    | none => (find? text opened (start + opened.utf8ByteSize)).getD text.utf8ByteSize
  let isDocument := group == 2 && (← m.text 1).contains ":to"
  let stop := if isDocument then documentEnd text (textBetween text (start + opened.utf8ByteSize) stop) stop else stop
  let stop := min (stop + opened.utf8ByteSize) text.utf8ByteSize
  emit type m.start stop
  goTo stop

def raku : Lexer := fun options states text =>
  runTable "Perl6Lexer" options states text 0 fun _ { name, options, .. } m => do
    if name == "brackets_callback" then return ← bracketed ((options.lookup "token_class").getD "Text") m
    emit "Text" m.start m.stop
    let { states, .. } ← get
    let isInPattern := states.length > 2 && states[1]? == some "token"
    match name with
    | "opening_brace_callback" => if isInPattern then remember (· + 1)
    | "closing_brace_callback" =>
      if isInPattern then
        remember (· - 1)
        if (← get).memory == 0 then modify fun context => { context with states := context.states.drop 1 }
    | _ =>
      remember fun _ => 1
      enter "root"

end Pygments

import Pygments.Lexer

/-!
# Languages in which indents say what belongs together

In YAML they do that everywhere. In stylesheets and templates like those of Haml, they say how long a comment is.
-/

namespace Pygments

/-! ## YAML -/

private structure Indents where
  /-- How far the current part is indented, and those around it, the innermost first. -/
  current : Int := -1
  outer : List Int := []
  /-- The same for a part that may start here. -/
  next : Int := 0
  /-- The same for a text that has several lines. -/
  text? : Option Int := none

/-- Goes to an outer part if a line is indented less than the current one. -/
private def Indents.leave (indents : Indents) (length : Int) : Indents :=
  match (indents.current :: indents.outer).dropWhile (length < ·) with
  | current :: outer => { indents with current, outer }
  | [] => { indents with current := -1, outer := [] }

def yaml : Lexer := fun options states text =>
  runTable "YamlLexer" options states text ({} : Indents) fun _ { name, options, .. } m => do
    let type (option : String) : TokenType := (options.lookup option).getD "Text"
    let emit (start stop : Nat) (type : TokenType := type "token_class") : RuleM Indents Unit :=
      if start < stop then Pygments.emit type start stop else return
    let length : Int := m.stop - m.start
    let indents := (← get).memory
    let endText : RuleM Indents Unit := modify fun context => { context with position := m.start, states := context.states.drop 2 }
    match name with
    | "reset_indent" =>
      remember fun _ => {}
      emit m.start m.stop
    | "save_indent" =>
      if !options.isSet "start" then
        remember ({ · with next := indents.next + length })
        return ← emit m.start m.stop
      let left := indents.leave length
      remember fun _ => { left with next := length }
      -- A line that starts between two parts has too many blanks.
      let kept := if indents.current <= length then length else if left.current < 0 then length - 1 else left.current
      emit m.start (m.start + kept.toNat)
      emit (m.start + kept.toNat) m.stop (type := (type "token_class").name ++ ".Error")
    | "set_indent" =>
      let entered := if indents.current < indents.next then
        { indents with current := indents.next, outer := indents.current :: indents.outer } else indents
      remember fun _ => if options.isSet "implicit" then entered else { entered with next := entered.next + length }
      emit m.start m.stop
    | "set_block_scalar_indent" =>
      let increment? := (← m.text 1).toNat?
      remember ({ · with text? := increment?.map fun increment => max indents.current 0 + increment })
      emit m.start m.stop
    | "parse_block_scalar_empty_line" =>
      let middle := m.start + (indents.text?.elim length (min length)).toNat
      emit m.start middle (type := type "indent_token_class")
      emit middle m.stop (type := type "content_token_class")
    | "parse_block_scalar_indent" =>
      let isOver : Bool := match indents.text? with
        | some indent => length < indent
        | none => length <= max indents.current 0
      if isOver then return ← endText
      remember ({ · with text? := indents.text?.getD length })
      emit m.start m.stop
    | "parse_plain_scalar_indent" => if length <= indents.current then endText else emit m.start m.stop
    | _ => emit m.start m.stop

/-! ## Stylesheets and templates -/

private structure Block where
  /-- The state for the lines of the block. -/
  state : String
  /-- The indent of the line that starts it. Its lines have more. -/
  indent : String

private structure Lines where
  /-- The indent of the last line. -/
  indent : String := ""
  block? : Option Block := none

/-- The lexer for Sass, Haml, or a relative of it. -/
def indented (name : String) : Lexer := fun options states text =>
  runTable name options states text ({} : Lines) fun _ { name, options, .. } m => do
    if name == "_indentation" then
      let indent ← m.text
      emit "Text.Whitespace" m.start m.stop
      let block? := (← get).memory.block?.filter fun block => indent.startsWith block.indent && indent != block.indent
      remember fun _ => { indent, block? }
      enter (block?.elim "content" (·.state))
    else
      emit ((options.lookup "token").getD "Text") m.start m.stop
      remember fun lines => { lines with block? := some { state := (options.lookup "state").getD "", indent := lines.indent } }

end Pygments

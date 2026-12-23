import Pygments.Lexer

/-! # XQuery, whose lexer has a second stack: the states that come after what is open -/

namespace Pygments

private abbrev XQueryM := RuleM (List String)

private def restart (state : String := "root") : XQueryM Unit := modify ({ · with states := [state] })

/-- Goes on in the state that is next on the second stack. -/
private def resume : XQueryM Unit := do
  if let state :: _ := (← get).memory then
    remember (·.drop 1)
    enter state

/-- The end of something in brackets. -/
private def close : XQueryM Unit := do
  let { states, memory, .. } ← get
  if memory.isEmpty then modify ({ · with states := if states.length > 1 then states.drop 1 else ["root"] })
  else if states.length > 1 then resume
  else restart

/-- The types of the groups of a match that opens something, by the state in which the lexer goes on. -/
private def openTypes : List (String × List TokenType) := [
  ("starttag", ["Name.Tag"]), ("processing_instruction", ["Literal.String.Doc"]), ("cdata_section", ["Literal.String.Doc"]),
  ("xmlcomment", ["Literal.String.Doc"])]

private def callTypes : List TokenType := ["Keyword", "Text.Whitespace", "Punctuation"]

def xQuery : Lexer := fun options states text =>
  runTable "XQueryLexer" options states text [] fun _ { name, .. } m => do
    /- Remembers a state for later, and enters another one or starts again. -/
    let push (later : String) (state? : Option String) (types : List TokenType) : XQueryM Unit := do
      emitGroups types m
      remember (later :: ·)
      state?.elim restart enter
    match name with
    | "punctuation_root_callback" => emitGroups ["Punctuation"] m; restart
    | "operator_root_callback" => emitGroups ["Operator"] m; restart
    | "popstate_callback" => emitGroups ["Punctuation"] m; close
    | "popstate_tag_callback" => emitGroups ["Name.Tag"] m; resume
    | "popstate_xmlcomment_callback" => emitGroups ["Literal.String.Doc"] m; resume
    | "popstate_kindtest_callback" =>
      let (start, stop) := m.place 1
      emit "Punctuation" start stop
      goTo stop
      if (← get).memory.head? == some "occurrenceindicator" then
        remember (·.drop 1)
        enter "operator"
        if stop < m.stop then
          emit "Punctuation" stop m.stop
          goTo m.stop
      else resume
    | "pushstate_root_callback" => push ((← get).states.headD "root") none ["Punctuation"]
    | "pushstate_operator_root_callback" => push "operator" none ["Punctuation"]
    | "pushstate_operator_root_validate_withmode" => push "operator" none ["Keyword", "Text.Whitespace", "Keyword"]
    | "pushstate_kindtest_callback" => push "kindtest" "kindtest" callTypes
    | "pushstate_operator_kindtest_callback" => push "operator" "kindtest" callTypes
    | "pushstate_operator_kindtestforpi_callback" => push "operator" "kindtestforpi" callTypes
    | "pushstate_occurrenceindicator_kindtest_callback" =>
      push "occurrenceindicator" "kindtest" ["Name.Tag", "Text.Whitespace", "Punctuation"]
    | _ =>
      let later := if name.startsWith "pushstate_element_content" then "element_content" else "operator"
      match openTypes.find? fun (kind, _) => name.endsWith s!"{kind}_callback" with
      | some ("starttag", types) => push later "start_tag" types
      | some ("xmlcomment", types) => push later "xml_comment" types
      | some (kind, types) => push later kind types
      | none => push "operator" none callTypes

end Pygments

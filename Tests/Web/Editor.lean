import Tests.Web.Lines
import Web.Editor

open Web

namespace WebTests

open Collab (Op)

/-! Tests write a document with its selections marked: `|` is a caret or the moving end of a
selection, `<` an anchor before it, and `>` an anchor after it. The first one is the main one. -/

def marked (text : String) : Editor := Id.run do
  let mut plain := ""
  let mut selections : Array Selection := #[]
  let mut anchor : Option Nat := none
  let mut head : Option Nat := none
  for c in text.toList do
    let position := plain.length
    if c == '<' then anchor := some position
    else if c == '|' then
      if let some open_ := anchor then
        selections := selections.push { anchor := open_, head := position }
        anchor := none
      else
        head := some position
        selections := selections.push (.caret position)
    else if c == '>' then
      if let some open_ := head then
        selections := selections.pop.push { anchor := position, head := open_ }
        head := none
    else
      plain := plain.push c
  let editor := Editor.open_ .tex 40 { text := .ofString plain }
  return { editor with
    selections := .ofMain (selections.getD 0 (.caret 0)) (selections.extract 1 selections.size) }

def show_ (editor : Editor) : String := Id.run do
  let text := editor.sheet.buffer.toString.toList
  let all := editor.selections.inOrder.map (·.1)
  let mut out := ""
  for position in [0:text.length + 1] do
    for selection in all do
      if selection.isEmpty then
        if selection.head == position then out := out.push '|'
      else
        if selection.anchor == position then
          out := out.push (if selection.anchor < selection.head then '<' else '>')
        if selection.head == position then out := out.push '|'
    if let some c := text[position]? then out := out.push c
  return out

def after (text : String) (actions : List Action) : Editor :=
  actions.foldl (fun editor action => (editor.perform action).1) (marked text)

def typing (text : String) : List Action :=
  text.toList.map fun c => .input { back := 0, text := String.singleton c }

def actionTests : Check Unit := do
  for (before, actions, result) in ([
      -- Typing and deleting
      ("ab|c", typing "xy", "abxy|c"),
      ("a<bc|d", typing "x", "ax|d"),
      ("a|bc>d", typing "x", "ax|d"),
      ("ab|", [.erase .left], "a|"),
      ("|ab", [.erase .left], "|ab"),
      ("a<bc|d", [.erase .left], "a|d"),
      ("ab|c", [.erase .right], "ab|"),
      ("one two|", [.erase .wordLeft], "one |"),
      ("one\n|two", [.erase .left], "one|two"),
      ("x = \\alpha|", [.erase .wordLeft], "x = |"),
      ("e\u0301|", [.erase .left], "|"),
      ("👩‍👩‍👧|!", [.erase .left], "|!"),
      ("      |x", [.erase .left], "    |x"),
      -- Brackets
      ("|", typing "{a}", "{a}|"),
      ("|", typing "{", "{|}"),
      ("|", typing "{" ++ [.erase .left], "|"),
      ("|x", typing "{", "{|x"),
      ("a |", typing "$x$", "a $x$|"),
      ("a|", typing "$", "a$|"),
      ("a |", typing "$$", "a $$|$$"),
      ("a |", typing "$$" ++ [.erase .left], "a $|$"),
      ("a |", typing "$$x$$", "a $$x$$|"),
      ("|", typing "\\[", "\\[|\\]"),
      ("|", typing "\\[" ++ [.erase .left], "\\|"),
      ("|", typing "\\[x\\]", "\\[x\\]|"),
      ("|", typing "\\[\\{(a)\\}", "\\[\\{(a)\\}|\\]"),
      ("a \\\\|", typing "[2", "a \\\\[2|]"),
      ("a \\|", typing "$", "a \\$|"),
      ("|", typing "\\left(", "\\left(|\\right)"),
      ("|", typing "\\left(" ++ [.erase .left], "\\left|"),
      ("|", typing "\\left\\{a\\right\\}", "\\left\\{a\\right\\}|"),
      ("|a|", typing "\\(", "\\(|a\\(|"),
      ("|\n|", typing "\\(x\\)", "\\(x\\)|\n\\(x\\)|"),
      -- Text in one piece
      ("|", [.input { back := 0, text := "\\cite{" }], "\\cite{|}"),
      ("|", [.input { back := 0, text := "\\cite{" }, .input { back := 0, text := "a}" }], "\\cite{a}|"),
      ("|", [.input { back := 0, text := "f(x)" }], "f(x)|"),
      ("ab|", [.input { back := 1, text := "{" }], "a{|"),
      ("a <word| b", typing "$", "a $<word|$ b"),
      ("a |word> b", typing "{", "a {|word>} b"),
      -- New lines
      ("  ab|c", [.newline], "  ab\n  |c"),
      ("\\begin{itemize}|", [.newline], "\\begin{itemize}\n  \\item |\n\\end{itemize}"),
      ("\\begin{align}|\n\\end{align}", [.newline], "\\begin{align}\n  |\n\\end{align}"),
      ("\\begin{a}|\n\\begin{a}\n\\end{a}", [.newline], "\\begin{a}\n  |\n\\end{a}\n\\begin{a}\n\\end{a}"),
      ("  \\item one|", [.newline], "  \\item one\n  \\item |"),
      ("  \\item |", [.newline], "  |"),
      -- Whole lines
      ("one\ntwo|", [.toggleComment], "one\n% two|"),
      ("  % one|", [.toggleComment], "  one|"),
      ("<one\n  two|", [.toggleComment], "<% one\n%   two|"),
      ("<one\n\ntwo|", [.indent], "<  one\n\n  two|"),
      ("  one\n <two|", [.outdent], "  one\n<two|"),
      ("a|", [.indent], "a |"),
      ("one\ntwo|\nthree", [.moveLines true], "two|\none\nthree"),
      ("one\ntwo|\nthree", [.moveLines false], "one\nthree\ntwo|"),
      ("one|\ntwo", [.moveLines true], "one|\ntwo"),
      ("one|\ntwo", [.copyLines], "one\none|\ntwo"),
      ("one\ntw|o\nthree", [.deleteLines], "one\n|three"),
      ("one\ntw|o", [.deleteLines], "one|"),
      -- Formatting
      ("a <word| b", [.wrap "\\textbf{" "}"], "a \\textbf{<word|} b"),
      ("a \\textbf{<word|} b", [.wrap "\\textbf{" "}"], "a <word| b"),
      ("a | b", [.wrap "\\emph{" "}"], "a \\emph{|} b"),
      -- Moving
      ("one t|wo", [.move .wordLeft false], "one |two"),
      ("one |two", [.move .wordLeft false], "|one two"),
      ("|one two", [.move .wordRight true], "<one| two"),
      ("a |\\section{b}", [.move .wordRight false], "a \\section|{b}"),
      ("  on|e", [.move .rowStart false], "  |one"),
      ("  |one", [.move .rowStart false], "|  one"),
      ("abc\nd|\nefg", [.move (.up 1) false], "a|bc\nd\nefg"),
      ("abc|\nd\nefg", [.move (.down 1) false, .move (.down 1) false], "abc\nd\nefg|"),
      ("a<bc|d", [.move .left false], "a|bcd"),
      ("a<bc|d", [.move .right false], "abc|d"),
      ("one two| three four five six seven eight nine", [.move .rowEnd false],
        "one two three four five six seven eight| nine"),
      -- Several carets
      ("a|b\na|b", typing "x", "ax|b\nax|b"),
      ("a|b|", [.erase .left], "|"),
      ("one| one one", [.addNextMatch, .addNextMatch], "<one| <one| one"),
      ("a|\nb", [.addCaret (.down 1)] ++ typing "x", "ax|\nbx|"),
      ("a|b|c", [.selectOne], "a|bc"),
      ("ab|", [.selectAll], "<ab|")] : List (String × List Action × String)) do
    let editor := after before actions
    expect s!"{repr before} then {repr actions}" (show_ editor) result
    let undone := (List.replicate actions.length Action.undo).foldl
      (fun editor action => (editor.perform action).1) editor
    expect s!"undo of {repr before} then {repr actions}" undone.sheet.buffer.toString
      (marked before).sheet.buffer.toString
    let redone := (List.replicate actions.length Action.redo).foldl
      (fun editor action => (editor.perform action).1) undone
    expect s!"redo of {repr before} then {repr actions}" redone.sheet.buffer.toString
      editor.sheet.buffer.toString

  expect "a word is one step to undo" (show_ (after "|" (typing "one two" ++ [.undo]))) "one|"
  expect "moving starts a new step"
    (show_ (after "|" (typing "ab" ++ [.move .left false] ++ typing "c" ++ [.undo]))) "a|b"
  expect "undo brings the selection back" (show_ (after "a <word| b" (typing "x" ++ [.undo]))) "a <word| b"
  expect "a new edit drops what was undone"
    (show_ (after "|" (typing "ab" ++ [.undo] ++ typing "c" ++ [.redo]))) "c|"

  for (before, position, grain, result) in ([
      ("one two|", 1, .word, "<one| two"),
      ("x \\cite{k}|", 4, .word, "x \\<cite|{k}"),
      ("one\ntwo|", 5, .line, "one\n<two|"),
      ("one\ntwo|", 1, .line, "<one\n|two"),
      ("a (b)|", 3, .word, "a (<b|)")] : List (String × Nat × Grain × String)) do
    expect s!"press {repr before} at {position}" (show_ ((marked before).press position grain false false)) result
  expect "drag by words" (show_ (((marked "one two three|").press 5 .word false false).dragTo 1))
    "|one two> three"
  expect "copy with nothing selected takes the line" (marked "one\ntw|o\nthree").copied "two\n"
  expect "copy several" (marked "<a|b<c|d").copied "a\nc"

end WebTests

import Collab.Discussion

/-! Where a comment is after its words were changed, deleted, and brought back. -/

namespace CollabTests.Comments

open Collab

/-- What someone does to the files. -/
inductive Action where
  | cut (doc : DocId) (words : String)
  /-- Puts something right behind the first place where the text has `place`. -/
  | paste (doc : DocId) (place words : String)
  /-- Several things to one file that arrive as one edit. -/
  | atOnce (actions : List Action)
  /-- Takes back what was done last to a file, which can be that something was taken back. -/
  | undo (doc : DocId)
  | restore (doc : DocId) (revision : Revision)

structure Scene where
  files : Std.HashMap DocId Document
  places : Whereabouts
  discussions : Discussions
deriving Inhabited

/-- How many characters come before some words. -/
def offsetOf (text words : String) : Nat := if words.isEmpty then 0 else ((text.splitOn words).headD "").length

partial def opOf (files : Std.HashMap DocId Document) : Action → DocId × Op
  | .cut doc words => (doc, [.retain (offsetOf (textOf doc) words), .delete words.length])
  | .paste doc place words => (doc, [.retain (offsetOf (textOf doc) place + place.length), .insert words])
  | .undo doc | .restore doc _ => (doc, [])
  | .atOnce actions =>
    let (_, doc, op) := actions.foldl (init := (files, "", [])) fun (files, _, done) action =>
      let (doc, op) := opOf files action
      let document := files.getD doc default
      let next := ((document.submit default document.revision op).1)
      (files.insert doc next, doc, Op.compose done op)
    (doc, op)
where
  textOf (doc : DocId) : String := (files.getD doc default).text.toString

def Scene.act (scene : Scene) (action : Action) : Scene :=
  let edit (doc : DocId) (change : Document → Document × Option Entry) : Scene :=
    let (document, entry) := change (scene.files.getD doc default)
    if entry.isNone then panic! "an edit was refused" else
    let (places, _) := scene.places.edit scene.discussions doc document
    { scene with files := scene.files.insert doc document, places }
  match action with
  | .undo doc => edit doc fun document => document.restore "ada" 0 (document.revision - 1)
  | .restore doc revision => edit doc fun document => document.restore "ada" 0 revision
  | action =>
    let (doc, op) := opOf scene.files action
    edit doc fun document => document.submit default document.revision op

/-- Finds the words in brackets, and returns the text without these. -/
def bracketed (text : String) : String × Option Span :=
  match text.splitOn "[" with
  | [before, rest] =>
    let words := (rest.splitOn "]").headD ""
    (text.replace "[" "" |>.replace "]" "", some { start := before.length, stop := before.length + words.length })
  | _ => (text, none)

/-- Puts brackets around a comment's words, or braces around its place if they are gone. -/
def show' (text : String) (mark : Mark) : String :=
  let all := Text.ofString text
  let (left, right) := if mark.isGone then ("{", "}") else ("[", "]")
  let rest : Span := { start := mark.span.stop, stop := all.length }
  all.slice { start := 0, stop := mark.span.start } ++ left ++ all.slice mark.span ++ right ++ all.slice rest

def paper : String := "We study groups.\nHere the [first theorem] holds.\nIt has a proof.\nThe end.\n"

def line : String := "Here the first theorem holds.\n"

def copied : String := "We study groups.\nHere the [first theorem] holds.\nBut no first theorem is like it.\n"

def figure (setting name : String) : String :=
  s!"\\begin\{figure}\n  {setting}\n  \\includegraphics\{{name}}\n\\end\{figure}\n"

/-- What people do, and what one of the files is then. Another one has the text `Notes.` from the start. -/
def cases : List (String × String × List Action × DocId × String) := [
  ("a word before it", paper, [.paste "a" "We " "also "], "a",
    "We also study groups.\nHere the [first theorem] holds.\nIt has a proof.\nThe end.\n"),
  ("a word in it", paper, [.paste "a" "first " "great "], "a",
    "We study groups.\nHere the [first great theorem] holds.\nIt has a proof.\nThe end.\n"),
  ("a word right behind it", paper, [.paste "a" "theorem" "s"], "a",
    "We study groups.\nHere the [first theorem]s holds.\nIt has a proof.\nThe end.\n"),
  ("half of it", paper, [.cut "a" "first "], "a",
    "We study groups.\nHere the [theorem] holds.\nIt has a proof.\nThe end.\n"),
  ("half of it, undone", paper, [.cut "a" "first ", .undo "a"], "a", paper),
  ("the other half of it, undone", paper, [.cut "a" " theorem", .undo "a"], "a", paper),
  ("half of it, and another word", paper, [.cut "a" "first ", .paste "a" "Here the " "last "], "a",
    "We study groups.\nHere the last [theorem] holds.\nIt has a proof.\nThe end.\n"),
  ("all of it", paper, [.cut "a" "first theorem"], "a", "We study groups.\nHere the {} holds.\nIt has a proof.\nThe end.\n"),
  ("something else in its place", paper, [.cut "a" "first theorem", .paste "a" "Here the " "le", .paste "a" "the le" "mma"],
    "a", "We study groups.\nHere the {lemma} holds.\nIt has a proof.\nThe end.\n"),
  ("undone", paper, [.cut "a" "first theorem", .undo "a"], "a", paper),
  ("undone in two steps", paper,
    [.cut "a" "first ", .cut "a" "theorem", .paste "a" "Here the " "theorem", .paste "a" "Here the " "first "],
    "a", paper),
  ("typed again", paper, [.cut "a" "first theorem", .paste "a" "Here the " "first theore", .paste "a" "first theore" "m"],
    "a", paper),
  ("a line moved down", paper, [.cut "a" line, .paste "a" "a proof.\n" line], "a",
    "We study groups.\nIt has a proof.\nHere the [first theorem] holds.\nThe end.\n"),
  ("a line moved down at once", paper, [.atOnce [.cut "a" line, .paste "a" "a proof.\n" line]], "a",
    "We study groups.\nIt has a proof.\nHere the [first theorem] holds.\nThe end.\n"),
  ("a line moved up at once", paper, [.atOnce [.cut "a" line, .paste "a" "" line]], "a",
    "Here the [first theorem] holds.\nWe study groups.\nIt has a proof.\nThe end.\n"),
  ("moved to another file", paper, [.cut "a" line, .paste "b" "Notes." line], "b", "Notes.Here the [first theorem] holds.\n"),
  ("moved together with something new", paper, [.cut "a" line, .paste "b" "Notes." s!" We add this. {line}And that."], "b",
    "Notes. We add this. Here the [first theorem] holds.\nAnd that."),
  ("only the words moved", paper, [.cut "a" "first theorem", .paste "b" "Notes." "first theorem"], "b", "Notes.[first theorem]"),
  ("pasted twice at once", paper, [.cut "a" line, .atOnce [.paste "a" "" line, .paste "a" "The end.\n" line]], "a",
    line ++ "We study groups.\n{}It has a proof.\nThe end.\n" ++ line),
  ("pasted twice, one after the other", paper, [.cut "a" line, .paste "a" "" line, .paste "a" "The end.\n" line], "a",
    "Here the [first theorem] holds.\nWe study groups.\nIt has a proof.\nThe end.\n" ++ line),
  ("the words in another sentence", paper, [.cut "a" line, .paste "a" "The end.\n" "No first theorem is like it.\n"], "a",
    "We study groups.\n{}It has a proof.\nThe end.\nNo first theorem is like it.\n"),
  ("a short word, undone", "It [is] so.\n", [.cut "a" "is", .undo "a"], "a", "It [is] so.\n"),
  ("a short word somewhere else", "It [is] so, and that was it.\n", [.cut "a" "is", .paste "a" "that " "is"], "a",
    "It {} so, and that iswas it.\n"),
  ("a short word in a line that moved", "One.\nIt [is] so here.\nTwo.\n",
    [.cut "a" "It is so here.\n", .paste "a" "Two.\n" "It is so here.\n"], "a", "One.\nTwo.\nIt [is] so here.\n"),
  ("other letters at its place", "It [is] so.\n", [.cut "a" "is", .paste "a" "It " "was"], "a", "It {was} so.\n"),
  ("an old version from before it changed", paper,
    [.paste "a" "first " "great ", .cut "a" "first great theorem", .paste "a" "Here the " "lemma", .restore "a" 1], "a", paper),
  ("a copy of it that is undone", copied, [.cut "a" "first theorem", .cut "a" "first theorem", .undo "a"], "a",
    "We study groups.\nHere the {} holds.\nBut no first theorem is like it.\n"),
  ("a copy of it that is undone, and then itself", copied,
    [.cut "a" "first theorem", .cut "a" "first theorem", .undo "a", .restore "a" 1], "a", copied),
  ("a copy of the words pasted alone", copied, [.cut "a" "first theorem", .paste "b" "Notes." "first theorem"], "a",
    "We study groups.\nHere the {} holds.\nBut no first theorem is like it.\n"),
  ("a copy of the line that moves", copied, [.cut "a" line, .paste "a" "" line], "a",
    "Here the [first theorem] holds.\nWe study groups.\nBut no first theorem is like it.\n"),
  ("a line like many others that moves at once", "One.\n[\\hline]\nTwo.\n\\hline\nThree.\n",
    [.atOnce [.cut "a" "\\hline\n", .paste "a" "" "\\hline\n"]], "a", "[\\hline]\nOne.\nTwo.\n\\hline\nThree.\n"),
  ("a line like many others that somebody adds", "One.\n[\\hline]\nTwo.\n\\hline\nThree.\n",
    [.cut "a" "\\hline\n", .paste "a" "" "\\hline\n"], "a", "\\hline\nOne.\n{}Two.\n\\hline\nThree.\n"),
  ("another figure", figure "[\\centering]" "one" ++ figure "\\centering" "two",
    [.cut "a" "\\centering", .paste "a" "" (figure "\\centering" "three")], "a",
    figure "\\centering" "three" ++ figure "{}" "one" ++ figure "\\centering" "two"),
  ("a figure that moves", figure "[\\centering]" "one" ++ figure "\\centering" "two",
    [.cut "a" (figure "\\centering" "one"), .paste "a" "" "Text.\n",
      .paste "a" "{two}\n\\end{figure}\n" (figure "\\centering" "one")], "a",
    "Text.\n" ++ figure "\\centering" "two" ++ figure "[\\centering]" "one"),
  ("letters with many bytes", "Größe [Ünïcödé 数学] 🙂 end\n", [.cut "a" "Ünïcödé 数学", .paste "a" "Größe " "🙂", .restore "a" 1],
    "a", "Größe [Ünïcödé 数学] 🙂 end\n"),
  ("every line of it, undone one by one", "One.\n[Two.\nThree.\nFour].\n",
    [.cut "a" "Two.\n", .cut "a" "Three.\n", .cut "a" "Four", .paste "a" "One.\n" "Four", .paste "a" "One.\n" "Three.\n",
      .paste "a" "One.\n" "Two.\n"], "a", "One.\n[Two.\nThree.\nFour].\n")]

def check : IO Bool := do
  for (name, text, actions, doc, expected) in cases do
    let (text, some span) := bracketed text | throw <| .userError s!"{name}: no words in brackets"
    let begin (text : String) : Document := ((Document.ofText default).submit default 0 [.insert text]).1
    let files := .ofList [("a", begin text), ("b", begin "Notes.")]
    let about := Excerpt.of (.ofString text) span
    let deed := .start "a" 1 span "Why?"
    let some discussions := Discussions.step ∅ { id := "d", comment := "c", user := "ada", time := 0, deed, about }
      | throw <| .userError s!"{name}: the comment was refused"
    let start : Scene := { files, discussions, places := ({} : Whereabouts).add "a" 1 "c" { span } }
    let scene := actions.foldl Scene.act start
    let found := scene.places.all.toList.map fun (_, doc, mark) =>
      (doc, show' (scene.files.getD doc default).text.toString (mark.getD default))
    unless found = [(doc, expected)] do
      IO.eprintln s!"FAILED comment after {name}: {found} instead of {(doc, expected)}"
      return false
  IO.println s!"comments: {cases.length} are where they should be"
  return true

end CollabTests.Comments

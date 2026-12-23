import Tests.Web.Editor

/-! One person's undo, selections, and compositions while other people edit the same text. -/

open Web

namespace WebTests

open Collab (Op)

def inserts (position : Nat) (text : String) : Op := [.retain position, .insert text]
def deletes (position count : Nat) : Op := [.retain position, .delete count]

/-- One thing that happens to an open document. -/
inductive Happening where
  | does (action : Action)
  | receives (op : Op)
  | starts
  /-- The composed text, as the whole of what an input method has inserted so far. -/
  | composes (text : String)
  | ends
deriving Repr

def happen (editor : Editor) : Happening → Editor
  | .does action => (editor.perform action).1
  | .receives op => editor.receive op
  | .starts => editor.compose (.ofSheet editor.sheet editor.selections.main)
  | .composes text =>
    match editor.composition with
    | some { window, .. } =>
      editor.composing (window.before ++ text ++ window.after) (window.before.length + text.length)
    | none => editor
  | .ends => editor.commit.1

def happenings (text : String) (all : List Happening) : Editor :=
  all.foldl happen (marked text)

/-- The text as drawn, with the caret where it is drawn. -/
def drawn (editor : Editor) : String :=
  let text := editor.shown.buffer.toString
  String.ofList (text.toList.take editor.shownCaret ++ ['|'] ++ text.toList.drop editor.shownCaret)

def types (text : String) : List Happening :=
  (typing text).map .does

def undo : Happening := .does .undo
def redo : Happening := .does .redo

def togetherTests : Check Unit := do
  for (name, before, all, result) in ([
      ("a remote edit before the caret moves it", "ab|c", [.receives (inserts 0 "XY")], "XYab|c"),
      ("a remote edit at the caret goes after it", "ab|c", [.receives (inserts 2 "X")], "ab|Xc"),
      ("a remote edit at the edges stays out of a selection", "a<bc|d",
        [.receives (inserts 1 "X"), .receives (inserts 4 "Y")], "aX<bc|Yd"),
      ("a remote edit inside grows a selection", "a<bc|d", [.receives (inserts 2 "X")], "a<bXc|d"),
      ("deleting around a selection empties it", "a<bc|d", [.receives (deletes 0 4)], "|"),
      ("undo keeps a remote edit made since", "|", types "ab" ++ [.receives (inserts 0 "X"), undo], "X|"),
      ("undo keeps a remote edit inside what it removes", "|",
        types "abcd" ++ [.receives (inserts 2 "XY"), undo], "XY|"),
      ("undo brings back text around a remote edit", "a<bcd|e",
        [.does (.erase .left), .receives (inserts 1 "X"), undo], "a<bcd|Xe"),
      ("undo skips what someone else deleted", "|",
        types "abcd" ++ [.receives (deletes 1 2), undo], "|"),
      ("redo after a remote edit", "|",
        types "ab" ++ [undo, .receives (inserts 0 "X"), redo], "ab|X"),
      ("undo at several carets", "a|b|", types "x" ++ [.receives (inserts 0 "Y"), undo], "Ya|b|"),
      ("typing goes on as one step across a remote edit", "|",
        types "ab" ++ [.receives (inserts 0 "X")] ++ types "cd" ++ [undo], "X|"),
      ("undo has nothing to do with other people's edits", "a|",
        [.receives (inserts 0 "X"), undo], "Xa|"),
      ("two steps with remote edits between", "|",
        types "a" ++ [.does (.move .right false), .receives (inserts 1 "X")] ++ types "b" ++
          [.receives (inserts 0 "Y"), undo, undo], "Y|X"),
      ("composing replaces the selection when it ends", "a<bc|d", [.starts, .composes "é", .ends], "aé|d"),
      ("composed text is one step to undo", "ab|", [.starts, .composes "´", .composes "é", .ends, undo], "ab|"),
      ("composing moves with a remote edit before it", "ab|c",
        [.starts, .composes "に", .receives (inserts 0 "XY"), .composes "日", .ends], "XYab日|c"),
      ("composing keeps a remote edit after it", "ab|c",
        [.starts, .composes "に", .receives (inserts 3 "XY"), .ends], "abに|cXY"),
      ("composing survives losing the text around it", "ab|cd",
        [.starts, .composes "に", .receives (deletes 1 2), .ends], "aに|d"),
      ("giving up a composition changes nothing", "ab|c", [.starts, .composes "に", .composes "", .ends], "ab|c"),
      ("a bracket in composed text brings along what closes it", "a | b",
        [.starts, .composes "\\emph{", .ends, .starts, .composes "x", .ends], "a \\emph{x|} b"),
      ("composed text steps over it", "|", types "(" ++ [.starts, .composes "a)", .ends], "(a)|"),
      ("undo of a composition keeps a remote edit", "ab|",
        [.starts, .composes "日本", .receives (inserts 0 "X"), .ends, undo], "Xab|")] :
      List (String × String × List Happening × String)) do
    expect name (show_ (happenings before all)) result

  expect "composed text is drawn in place" (drawn (happenings "ab|cd" [.starts, .composes "日本"])) "ab日本|cd"
  expect "composed text is not in the document yet"
    (happenings "ab|cd" [.starts, .composes "日本"]).sheet.buffer.toString "abcd"
  expect "a remote edit shows while composing"
    (drawn (happenings "ab|cd" [.starts, .composes "日本", .receives (inserts 0 "X")])) "Xab日本|cd"
  expect "the accent menu replaces the letter before the caret"
    (show_ (happenings "caf|" (types "e" ++ [.does (.input { back := 1, text := "é" })]))) "café|"

  for (window, value, typed) in ([
      (({ before := "aa", after := "b" } : InputWindow), "aaab", ({ back := 0, text := "a" } : InputWindow.Typed)),
      ({ before := "e", after := "x" }, "éx", { back := 1, text := "é" }),
      ({ before := "ab", selected := "cd", after := "" }, "abc", { back := 0, text := "c" }),
      ({ before := "teh", after := "" }, "the ", { back := 2, text := "he " }),
      ({ before := "ab", after := "ab" }, "abab", { back := 0, text := "" })] :
      List (InputWindow × String × InputWindow.Typed)) do
    expect s!"typed {repr value}" (window.typed value) typed

  -- Everyone else writes capitals and this person writes small letters, so undoing everything must
  -- leave exactly the capitals.
  for round in [0:200] do
    let mut editor := marked "|"
    let mut steps := 0
    for _ in [0:(← random 5 40)] do
      let choice ← random 0 9
      let position ← random 0 editor.sheet.length
      if choice < 4 then
        editor := editor.receive (inserts position (← pick #["A", "BC", "D\nE"]))
      else if choice < 8 then
        editor := (editor.press position .character false false)
        editor := (editor.perform (.paste (← pick #["a", "bc", "d\ne"]))).1
        steps := steps + 1
      else if choice == 8 then
        editor := (editor.perform .undo).1
      else
        editor := (editor.perform .redo).1
    let everything := editor.sheet.buffer.toString
    for _ in [0:steps] do
      editor := (editor.perform .undo).1
    let capitals := editor.sheet.buffer.toString
    check s!"undoing everything leaves the others' text {round}" (capitals.all fun c => c.isUpper || c == '\n')
      fun _ => repr capitals |>.pretty
    expect s!"undo loses none of the others' text {round}" (capitals.toList.filter Char.isUpper)
      (everything.toList.filter Char.isUpper)
    for _ in [0:steps] do
      editor := (editor.perform .redo).1
    check s!"redoing everything keeps the others' text {round}"
      ((editor.sheet.buffer.toString.toList.filter Char.isUpper) == capitals.toList.filter Char.isUpper)
    sameLines s!"lines after remote edits {round}" editor.sheet.lines (.build .tex 40 editor.sheet.buffer)

end WebTests

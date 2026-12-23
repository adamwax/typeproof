import Web.History
import Web.Input

/-!
One open document as this person sees it. Every function that changes the text returns the edit
to send to the server, which is empty when nothing changed.
-/

namespace Web

open Collab (Draft Manner Op Pending Review Revision Submission Suggestion SuggestionId UserId)

inductive Action where
  | input (typed : InputWindow.Typed)
  | paste (text : String)
  | newline
  | erase (motion : Motion)
  | indent
  | outdent
  | toggleComment
  | wrap (opening closing : String)
  | moveLines (up : Bool)
  | copyLines
  | deleteLines
  | move (motion : Motion) (extend : Bool)
  | addCaret (motion : Motion)
  | addNextMatch
  | selectAll
  | selectLine
  | selectOne
  | undo
  | redo
deriving BEq, Repr, Inhabited

/-- What was put in to close a bracket, such as `}` or `\right)`. Whoever types it steps over it. -/
structure Closer where
  /-- Where the bracket is. -/
  opening : Nat
  /-- Where this is. -/
  position : Nat
  text : String
deriving BEq, Repr, Inhabited

/-- A name that was just taken from a list, as an argument in braces. -/
structure TakenName where
  /-- Where it ends. -/
  stop : Nat
  /-- Whether a comma and another name can follow it there. -/
  isListed : Bool
deriving BEq, Repr, Inhabited

structure Editor where
  sheet : Sheet
  /-- The file by the rules of the server, with what people suggest in it. Whoever makes an edit has to say what it is then. -/
  draft : Draft := default
  /-- Who writes in it. -/
  user : UserId := ""
  /-- How this person writes: for good, or as a suggestion that is called this. -/
  manner : Manner := .edit []
  /-- Whether they cannot write in any other way, not even to take back what they once wrote for good. -/
  mustSuggest : Bool := false
  selections : Selections := .single (.caret 0)
  history : History := {}
  composition : Option Composition := none
  closers : Array Closer := #[]
  /-- Where the Tab key goes on to, after something was put in that has more places to fill in. -/
  stops : List Nat := []
  taken : Option TakenName := none
  /-- What a drag started from, and how much it selects at a time. -/
  drag : Option (Selection × Grain) := none
  /-- Changes whenever the caret should be shown steadily and brought into view. -/
  beat : Nat := 0
deriving Inhabited

namespace Editor

def indentUnit : Nat := 2

def open_ (language : Highlight.Language) (columns : Nat) (draft : Draft) (user : UserId := "") : Editor :=
  { sheet := .ofBuffer (.ofString draft.text.toString) language columns (suggested := .ofReview draft.review), draft, user }

/-- What to draw: the document, with the text being composed in place. -/
def shown (editor : Editor) : Sheet :=
  match editor.composition with
  | some composition => composition.sheet
  | none => editor.sheet

/-- Where a position in the document is drawn. -/
def shownPosition (editor : Editor) (position : Nat) : Nat :=
  match editor.composition with
  | some composition =>
    if position < composition.stop || (position == composition.stop && composition.start < composition.stop) then
      min position (composition.start + composition.text.length)
    else if position == composition.stop then position
    else position - (composition.stop - composition.start) + composition.text.length
  | none => position

/-- The caret as drawn. -/
def shownCaret (editor : Editor) : Nat :=
  match editor.composition with
  | some composition => composition.start + composition.caret
  | none => editor.selections.main.head

/-- Whether that is before what is struck out there. -/
def caretIsBefore (editor : Editor) : Bool := editor.composition.isSome || editor.selections.main.headIsBefore

/-- Where the caret stands. -/
def caretPlace (editor : Editor) : Place := editor.shown.place editor.shownCaret editor.caretIsBefore

/-- Whether there is one caret, with nothing selected but what is being composed. -/
def hasOneCaret (editor : Editor) : Bool :=
  editor.selections.others.isEmpty && (editor.selections.main.isEmpty || editor.composition.isSome)

/-- Where someone is writing. Once the caret has gone elsewhere, that is nowhere. -/
def writing (editor : Editor) : Array Nat :=
  if editor.composition.isSome then #[editor.shownCaret]
  else if editor.history.open_.isSome then editor.selections.inOrder.map (·.1.head)
  else #[]

def beats (editor : Editor) : Editor := { editor with beat := editor.beat + 1 }

def select (editor : Editor) (selections : Selections) : Editor :=
  { editor with selections, stops := [], taken := none, history := editor.history.close }.beats

def isCloser (c : Char) : Bool :=
  c == '}' || c == ']' || c == ')' || c == '$'

/-- Changes the text and everything that marks a place in it, except the selections. -/
def advance (editor : Editor) (op : Op) : Editor :=
  let sheet := editor.sheet.apply op
  let closers := (editor.closers.map fun closer => { closer with
    opening := shift op closer.opening .after, position := shift op closer.position .after }).filter
      fun { position, text, .. } => sheet.buffer.slice position (position + text.length) == text
  let stops := editor.stops.map (shift op · .after)
  let taken := editor.taken.map fun name => { name with stop := shift op name.stop .before }
  { editor with sheet, closers, stops, taken }

/-- Puts the composed text back in place after the document or the text itself changed. -/
def recompose (editor : Editor) (composition : Composition) : Editor :=
  let sheet := editor.sheet.replace
    { start := composition.start, stop := composition.stop, text := composition.text }
  { editor with composition := some { composition with sheet } }

/-- Takes over what the file is now, and what people suggest in it. -/
def know (editor : Editor) (draft : Draft) : Editor :=
  if draft.review.isEmpty && editor.sheet.suggested.isEmpty then { editor with draft } else
  let editor := { editor with draft, sheet := editor.sheet.suggest (.ofReview draft.review) }
  match editor.composition with
  | some composition => editor.recompose composition
  | none => editor

/-- Takes in someone else's edit, and whether that `reopens` suggestions. If it strikes out what is beside a caret, the caret stays on
its side of it. -/
def receive (editor : Editor) (op : Op) (reopens : Bool := false) : Editor :=
  let changes := Change.ofOp op
  let onItsSide (selection : Selection) : Selection :=
    if editor.sheet.suggested.isStruckAt selection.head then selection
    else { selection with isBefore := !changes.any fun { start, stop, .. } => start < selection.head && selection.head ≤ stop }
  let editor := { editor.advance op with
    selections := (editor.selections.map onItsSide).follow op
    history := editor.history.follow op editor.sheet.buffer reopens
    drag := editor.drag.map fun (origin, grain) => (Selection.follow op origin, grain) }
  match editor.composition with
  | none => editor
  | some composition =>
    let replaced := Selection.follow op { anchor := composition.start, head := composition.stop }
    editor.recompose { composition with start := replaced.start, stop := replaced.stop }

/-- Takes over what the file is after an edit of this person's own, where `old` is the editor before it. A caret that has erased
something wants to go past that, but if nothing is left there to go past, it stays on its side of what was struck out before. -/
def knowAfter (editor old : Editor) (op : Op) (draft : Draft) : Editor :=
  let new := editor.know draft
  if new.sheet.suggested.struck.isEmpty then new
  else
    let (before, moved, after) := (old.sheet.suggested, editor.sheet.suggested, new.sheet.suggested)
    let erased := (Change.ofOp op).filter (·.text.isEmpty)
    { new with selections := new.selections.map fun selection =>
        let { head, isBefore, .. } := selection
        match erased.find? fun change => selection.isEmpty && shift op change.start .before == head with
        | none => selection
        | some { start, stop, .. } =>
          let isStruck := moved.lengthAt head < after.lengthAt head
          let isBehind := before.isStruckAt start
          { selection with isBefore :=
              if isBefore then isStruck || !isBehind || !(before.struckIn (start + 1) stop).isEmpty else !isStruck && !isBehind } }

/-- The edit that takes back another one, which has not been made yet. -/
def inverseOf (editor : Editor) (edit : Submission) : Submission :=
  let brings := editor.draft.review.taken edit.op
  -- What this person has just suggested to add strikes nothing out when it goes.
  let isTheirs := edit.manner.onlySuggests && Takeback.bringsNothing edit && brings.all (·.length == 0)
  Takeback.bringing { edit with op := editor.sheet.buffer.inverseOf edit.op } (if isTheirs then [] else brings)

/-- The edits that take back another one, which has not been made yet, one after the other. That is a single one, unless only one for
each place brings back exactly what people suggest. -/
def takeBack (editor : Editor) (edit : Submission) : List Submission :=
  let { draft, user, .. } := editor
  let inverse := editor.inverseOf edit
  if Takeback.bringsNothing inverse || Review.isAtOnePlace inverse.op then [inverse]
  else
    let after := Pending.after user draft edit
    let isExact (back : List Submission) : Bool := Takeback.isSame (back.foldl (Pending.after user) after) draft
    if isExact [inverse] then [inverse]
    else
      let places := Takeback.places inverse
      if places.length ≤ Takeback.mostPlaces && isExact places then places else [inverse]

/-- Makes an edit of this person's own. All that it suggests is one suggestion, unless its places `areApart`. -/
def edit (editor : Editor) (changes : Array Change) (kind : EditKind) (selections : Op → Selections)
    (joins : Bool := true) (areApart : Bool := false) : Editor × Submission :=
  let changes := changes.filter fun change => change.start < change.stop || !change.text.isEmpty
  let op := Change.toOp changes
  if changes.isEmpty then
    (editor.select (selections op), default)
  else
    let { history, draft, user, manner, .. } := editor
    let joins := joins && history.canJoin kind manner.onlySuggests
    let edit : Submission := { op, manner := match manner with
      | .suggest name _ brings => .suggest ((if joins then history.suggestion? else none).getD name) areApart brings
      | .edit _ => manner }
    let history := history.record (editor.takeBack edit) editor.selections kind editor.beat <|
      if joins then some (Takeback.both user (Pending.after user draft edit)) else none
    ({ editor.advance op with selections := selections op, taken := none, history }.beats, edit)

/-- What to do at one selection. `anchor` and `head` say where its ends go, counted from the start of
the first change. A caret can go before what is struck out there. -/
structure Touch where
  changes : Array Change
  anchor : Nat
  head : Nat
  isBefore : Bool := true

def Touch.caretAfter (change : Change) : Touch :=
  { changes := #[change], anchor := change.text.length, head := change.text.length }

/-- Makes changes at every selection. Those at one of them belong together. -/
def editEach (editor : Editor) (kind : EditKind) (touch : Selection → Touch) (joins : Bool := true) :
    Editor × Submission :=
  let clip (changes : Array Change) (passed : Nat) : Array Change × Nat :=
    changes.foldl (init := (#[], passed)) fun (changes, passed) change =>
      let start := max change.start passed
      let stop := max change.stop start
      (changes.push { change with start, stop }, stop)
  let (touches, _) := editor.selections.inOrder.foldl (init := ((#[] : Array (Touch × Bool)), 0))
    fun (touches, passed) (selection, isMain) =>
      let touch := touch selection
      let (changes, passed) := clip touch.changes passed
      (touches.push ({ touch with changes }, isMain), passed)
  let (main, others, _, _) := touches.foldl (init := (Selection.caret 0, (#[] : Array Selection), 0, 0))
    fun (main, others, added, removed) ({ changes, anchor, head, isBefore }, isMain) =>
      let start := ((changes[0]?.map (·.start)).getD 0) + added - removed
      let selection : Selection := { anchor := start + anchor, head := start + head, isBefore }
      let added := added + (changes.map (·.text.length)).sum
      let removed := removed + (changes.map fun change => change.stop - change.start).sum
      if isMain then (selection, others, added, removed) else (main, others.push selection, added, removed)
  editor.edit (touches.flatMap (·.1.changes)) kind (fun _ => .ofMain main others) joins
    (areApart := touches.size > 1 && touches.all (·.1.changes.size == 1))

/-- Puts something around selected text, which stays selected. -/
def Touch.around (selection : Selection) (opening closing : String) : Touch :=
  let { anchor, head, .. } := selection
  let (start, stop) := (selection.start, selection.stop)
  { changes := if start == stop then #[{ start, stop, text := opening ++ closing }]
      else #[{ start, stop := start, text := opening }, { start := stop, stop, text := closing }]
    anchor := opening.length + (anchor - start), head := opening.length + (head - start) }

/-- Changes whole lines, leaving the selections around the text they were around. -/
def editLines (editor : Editor) (changes : Array Change) : Editor × Submission :=
  editor.edit changes .whole fun op => editor.selections.map fun selection =>
    if selection.isEmpty then .caret (shift op selection.head .after)
    else
      let start := shift op selection.start .before
      let stop := shift op selection.stop .after
      if selection.anchor ≤ selection.head then { anchor := start, head := stop }
      else { anchor := stop, head := start }

/-- The first and last line of each run of lines that has something selected. -/
def lineBlocks (editor : Editor) : Array (Nat × Nat) :=
  let buffer := editor.sheet.buffer
  editor.selections.inOrder.foldl (init := #[]) fun blocks (selection, _) =>
    let first := buffer.lineAt selection.start
    let last := buffer.lineAt selection.stop
    let last := if last > first && buffer.lineStart last == selection.stop then last - 1 else last
    match blocks.back? with
    | some (before, stop) =>
      if first ≤ stop + 1 then blocks.pop.push (before, max stop last) else blocks.push (first, last)
    | none => blocks.push (first, last)

def selectedLines (editor : Editor) : Array Nat :=
  editor.lineBlocks.flatMap fun (first, last) => (Array.range (last + 1 - first)).map (first + ·)

def closerOf : Char → Option Char
  | '{' => some '}'
  | '[' => some ']'
  | '(' => some ')'
  | '$' => some '$'
  | _ => none

/-- Whether what is at `position` has a backslash before it that belongs to it. -/
def isEscaped (buffer : Buffer) (position : Nat) : Bool :=
  ((buffer.slice (position - 40) position).takeEndWhile (· == '\\')).copy.length % 2 == 1

/-- What an opening bracket that is typed at `position` brings along: `\]` for `\[`, and `\right)` for `\left(`. In front of
a word, that is nothing. A `$` after a word closes a formula. -/
def pairAt? (editor : Editor) (opening : Char) (position : Nat) : Option String := do
  let { buffer, .. } := editor.sheet
  let closer ← closerOf opening
  guard <| editor.closers.any (·.position == position) || (buffer.char? position).all fun c =>
    Sheet.classOf c == .space || isCloser c || ",.;:".contains c
  let isEscaped := isEscaped buffer position
  if opening == '$' then
    let before := if position = 0 then none else buffer.char? (position - 1)
    guard (!isEscaped && !before.any fun c => c == '$' || Sheet.classOf c == .word)
    return "$"
  let start := if isEscaped then position - 1 else position
  let closer := if isEscaped then s!"\\{closer}" else closer.toString
  return if buffer.slice (start - 5) start == "\\left" then s!"\\right{closer}" else closer

/-- Goes on to the next place that waits to be filled in, if there is one after the caret. -/
def toStop? (editor : Editor) : Option Editor := do
  let stop :: stops := editor.stops | none
  guard (editor.selections.others.isEmpty && editor.selections.main.stop ≤ stop)
  return { editor.select (.single (.caret stop)) with stops }

/-- Goes out of the braces around a name that was just taken if `letter` can neither go on with it nor start another one. -/
def leaveName (editor : Editor) (letter : Char) : Editor :=
  match editor.taken with
  | some { stop, isListed } =>
    let isInside := Sheet.classOf letter == .word || letter == '}' || letter == ',' && isListed
    if isInside || editor.sheet.buffer.char? stop != some '}' then editor
    else editor.select (.single (.caret (stop + 1)))
  | none => editor

/-- Puts in what was typed as it is. -/
def putPlainly (editor : Editor) (typed : InputWindow.Typed) : Editor × Submission :=
  let { main, .. } := editor.selections
  let isSpace (c : Char) : Bool := Sheet.classOf c == .space
  let startsWord := typed.text.front?.any isSpace && main.head > 0 &&
    !(editor.sheet.buffer.char? (main.head - 1)).any isSpace
  editor.editEach .type (joins := !startsWord) fun selection =>
    let stop := min (selection.stop + typed.ahead) editor.sheet.length
    .caretAfter { start := selection.start - typed.back, stop, text := typed.text }

/-- Keeps in mind that these were put in. The ones from long before count like any other text. -/
def noteClosers (editor : Editor) (closers : Array Closer) : Editor :=
  { editor with closers := editor.closers.extract (editor.closers.size - 50) ++ closers }

/-- Puts a bracket at each caret, and what closes it behind that. -/
def putPair (editor : Editor) (opening : Char) (closing : Selection → String) : Editor × Submission :=
  let (after, op) := editor.editEach .type fun selection =>
    { changes := #[{ start := selection.head, stop := selection.head, text := s!"{opening}{closing selection}" }]
      anchor := 1, head := 1 }
  let closers := (editor.selections.inOrder.zip after.selections.inOrder).map fun ((old, _), ({ head, .. }, _)) =>
    { opening := head - 1, position := head, text := closing old }
  (after.noteClosers closers, op)

/-- Steps over what closes a bracket at each caret, if `letter` is the last of it and the rest has been typed before. That
rest goes, because it is there twice. -/
def stepOver? (editor : Editor) (letter : Char) : Option (Editor × Submission) := do
  let { buffer, .. } := editor.sheet
  let passed ← editor.selections.inOrder.mapM fun (selection, _) => do
    guard selection.isEmpty
    let { text, .. } ← editor.closers.find? (·.position == selection.head)
    let typed := (text.dropEnd 1).copy
    let start := selection.head - typed.length
    guard (text.back? == some letter && buffer.slice start selection.head == typed)
    guard (typed.isEmpty || !isEscaped buffer start)
    return (selection.head, text.length)
  let editor := { editor with closers := editor.closers.filter fun closer => passed.all (·.1 != closer.position) }
  if passed.all (·.2 == 1) then
    return ({ editor with selections := editor.selections.map (.caret <| ·.head + 1) }.beats, default)
  return editor.editEach .type fun { head, .. } =>
    let length := ((passed.find? (·.1 == head)).map (·.2)).getD 1
    { changes := #[{ start := head + 1 - length, stop := head, text := "" }], anchor := length, head := length }

/-- Whether `position` is between two `$` of which the second was put in. Another one there makes a formula on lines of its
own out of them. -/
def isInDollars (editor : Editor) (position : Nat) : Bool :=
  (editor.closers.any fun closer => closer.position == position && closer.opening + 1 == position && closer.text == "$") &&
    (position < 2 || editor.sheet.buffer.char? (position - 2) != some '$')

def typeLetter (editor : Editor) (letter : Char) : Editor × Submission :=
  let all := editor.selections.inOrder.map (·.1)
  let { main, .. } := editor.selections
  let { buffer, .. } := editor.sheet
  -- The next argument has its braces already.
  if letter == '{' && editor.stops.head? == some (main.head + 1) && buffer.char? main.head == some '{' then
    (editor.toStop?.getD editor, default)
  else if letter == '$' && all.all fun selection => selection.isEmpty && editor.isInDollars selection.head then
    editor.putPair '$' fun _ => "$"
  else if let some stepped := editor.stepOver? letter then stepped
  else match closerOf letter with
    | some closing =>
      if all.all (!·.isEmpty) then
        editor.editEach .whole fun selection =>
          .around selection letter.toString closing.toString
      else if all.all fun selection => selection.isEmpty && (editor.pairAt? letter selection.head).isSome then
        editor.putPair letter fun selection => (editor.pairAt? letter selection.head).getD ""
      else editor.putPlainly { back := 0, text := letter.toString }
    | none => editor.putPlainly { back := 0, text := letter.toString }

/-- Makes two edits, which are one for the server. -/
def inTurn (editor : Editor) (first second : Editor → Editor × Submission) : Editor × Submission :=
  let { draft, user, .. } := editor
  let (editor, one) := first editor
  let (editor, other) := second { editor with draft := Pending.after user draft one }
  (editor, (Takeback.both user draft one other).1)

/-- Takes in what was typed. Of a text that comes in one piece, the last letter can still open or close a bracket. -/
def type (editor : Editor) (typed : InputWindow.Typed) : Editor × Submission :=
  match typed.text.front?, typed.text.back? with
  | some first, some last =>
    if typed.back > 0 || typed.ahead > 0 then editor.putPlainly typed
    else
      let editor := editor.leaveName first
      if typed.text.length = 1 then editor.typeLetter last
      else
        editor.inTurn (·.putPlainly { typed with text := (typed.text.dropEnd 1).copy }) (·.typeLetter last)
  | _, _ => editor.putPlainly typed

/-- The indentation of a line, and the rest of it. -/
def splitIndent (line : String) : String × String :=
  let stop := Text.scan line (fun byte => byte != 0x20 && byte != 0x09) 0
  (Text.between line 0 stop, Text.between line stop line.utf8ByteSize)

/-- The environment that `line` opens at its very end, such as `itemize`. -/
def openedAtEnd (line : String) : Option String :=
  match (line.splitOn "\\begin{").getLast? with
  | some last =>
    if last.length == line.length then none
    else match last.splitOn "}" with
      | [name, rest] =>
        let options := rest.trimAscii.copy
        if options.isEmpty || (options.startsWith "[" && options.endsWith "]") then some name else none
      | _ => none
  | none => none

/-- Whether `\end{name}` follows for an environment opened just before line `line`. -/
partial def isClosed (buffer : Buffer) (name : String) (line depth : Nat) : Bool :=
  if line ≥ buffer.lineCount then false
  else
    let text := buffer.line line
    let count (marker : String) : Nat := (text.splitOn marker).length - 1
    let depth := depth + count s!"\\begin\{{name}}"
    let ends := count s!"\\end\{{name}}"
    if ends ≥ depth then true else isClosed buffer name (line + 1) (depth - ends)

/-- What the first line inside a new environment starts with. -/
def firstLine (indent name : String) : String :=
  indent ++ "".pushn ' ' indentUnit ++
    (if name == "itemize" || name == "enumerate" || name == "description" then "\\item " else "")

def newline (editor : Editor) : Editor × Submission :=
  let editor := { editor.leaveName '\n' with stops := [] }
  let buffer := editor.sheet.buffer
  editor.editEach .whole fun selection =>
    let line := buffer.lineAt selection.start
    let lineStart := buffer.lineStart line
    let before := buffer.slice lineStart selection.start
    let after := buffer.slice selection.stop (buffer.lineEnd (buffer.lineAt selection.stop))
    let (indent, content) := splitIndent before
    let isTex := editor.sheet.lines.language == .tex
    let change (text : String) : Change := { start := selection.start, stop := selection.stop, text }
    match (if isTex then openedAtEnd before else none) with
    | some name =>
      let inner := firstLine indent name
      if after.trimAscii.isEmpty && !isClosed buffer name (line + 1) 1 then
        { changes := #[change s!"\n{inner}\n{indent}\\end\{{name}}"]
          anchor := inner.length + 1, head := inner.length + 1 }
      else
        .caretAfter (change s!"\n{inner}")
    | none =>
      if isTex && content.startsWith "\\item" then
        if content.trimAscii.copy == "\\item" && after.trimAscii.isEmpty then
          .caretAfter { start := lineStart + indent.length, stop := selection.stop, text := "" }
        else
          .caretAfter (change s!"\n{indent}\\item ")
      else
        .caretAfter (change s!"\n{indent}")

def erase (editor : Editor) (motion : Motion) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  let kind := match motion with
    | .left => .erase
    | .right => .eraseForward
    | _ => .whole
  editor.editEach kind fun selection =>
    let gone (start stop : Nat) (isBefore : Bool) : Touch :=
      { changes := #[{ start, stop, text := "" }], anchor := 0, head := 0, isBefore }
    let position := selection.head
    let target := editor.sheet.move selection motion
    if !selection.isEmpty then gone selection.start selection.stop false
    -- What is struck out there has gone already.
    else if target.head == position then gone position position target.isBefore
    else match motion with
      | .left =>
        let closer? := editor.closers.find? fun closer => closer.position == position && closer.opening + 1 == position
        if let some { text, .. } := closer? then gone (position - 1) (position + text.length) true
        else
          let lineStart := buffer.lineStart (buffer.lineAt position)
          let before := buffer.slice lineStart position
          let isIndent := before.length > indentUnit && before.all (· == ' ')
          gone (if isIndent then position - ((before.length - 1) % indentUnit + 1) else target.head) position true
      | _ => gone (min target.head position) (max target.head position) (target.head < position)

def indent (editor : Editor) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  if editor.selections.inOrder.all (·.1.isEmpty) then
    editor.editEach .whole fun selection =>
      let column := selection.head - buffer.lineStart (buffer.lineAt selection.head)
      .caretAfter { start := selection.head, stop := selection.head
                    text := "".pushn ' ' (indentUnit - column % indentUnit) }
  else
    editor.editLines (editor.selectedLines.filterMap fun line =>
      let start := buffer.lineStart line
      if buffer.lineEnd line == start then none
      else some { start, stop := start, text := "".pushn ' ' indentUnit })

def outdent (editor : Editor) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  editor.editLines (editor.selectedLines.filterMap fun line =>
    let start := buffer.lineStart line
    let (indent, _) := splitIndent (buffer.line line)
    let removed := if indent.startsWith "\t" then 1 else min indentUnit indent.length
    if removed = 0 then none else some { start, stop := start + removed, text := "" })

def toggleComment (editor : Editor) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  let lines := editor.selectedLines.filterMap fun line =>
    let (indent, content) := splitIndent (buffer.line line)
    if content.isEmpty then none else some (buffer.lineStart line, indent.length, content)
  let shallowest := lines.foldl (fun least (_, indent, _) => min least indent) 1000
  if lines.all fun (_, _, content) => content.startsWith "%" then
    editor.editLines (lines.map fun (start, indent, content) =>
      { start := start + indent, stop := start + indent + (if content.startsWith "% " then 2 else 1)
        text := "" })
  else
    editor.editLines (lines.map fun (start, _, _) =>
      { start := start + shallowest, stop := start + shallowest, text := "% " })

/-- Puts `opening` and `closing` around each selection, or takes them away if they are there. -/
def wrap (editor : Editor) (opening closing : String) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  let wrapped (selection : Selection) : Bool :=
    opening.length ≤ selection.start &&
    buffer.slice (selection.start - opening.length) selection.start == opening &&
    buffer.slice selection.stop (selection.stop + closing.length) == closing
  let areWrapped := editor.selections.inOrder.all (wrapped ·.1)
  editor.editEach .whole fun selection =>
    let { anchor, head, .. } := selection
    let (start, stop) := (selection.start, selection.stop)
    if !areWrapped then .around selection opening closing
    else
      let (before, after) := (start - opening.length, stop + closing.length)
      { changes := if start == stop then #[{ start := before, stop := after, text := "" }]
          else #[{ start := before, stop := start, text := "" }, { start := stop, stop := after, text := "" }]
        anchor := anchor - start, head := head - start }

/-- Moves the lines around the main selection past the line above or below. -/
def moveLines (editor : Editor) (up : Bool) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  let editor := { editor with selections := .single editor.selections.main }
  match editor.lineBlocks[0]? with
  | none => (editor, default)
  | some (first, last) =>
    if (up && first = 0) || (!up && last + 1 ≥ buffer.lineCount) then (editor, default)
    else
      let start := buffer.lineStart first
      let stop := buffer.lineEnd last
      let main := editor.selections.main
      let moved (by_ : Nat → Nat) : Selections :=
        .single { anchor := by_ main.anchor, head := by_ main.head, goal := main.goal }
      if up then
        let above := buffer.line (first - 1)
        editor.edit #[{ start := start - (above.length + 1), stop := start, text := "" },
            { start := stop, stop := stop, text := "\n" ++ above }] .whole
          fun _ => moved (· - (above.length + 1))
      else
        let below := buffer.line (last + 1)
        editor.edit #[{ start, stop := start, text := below ++ "\n" },
            { start := stop, stop := stop + below.length + 1, text := "" }] .whole
          fun _ => moved (· + (below.length + 1))

/-- Repeats the selected lines below themselves and moves on to the copy. -/
def copyLines (editor : Editor) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  let changes := editor.lineBlocks.map fun (first, last) =>
    let start := buffer.lineStart first
    let stop := buffer.lineEnd last
    ({ start, stop := start, text := buffer.slice start stop ++ "\n" } : Change)
  editor.edit changes .whole fun op =>
    editor.selections.map fun selection => { anchor := shift op selection.anchor .after
                                             head := shift op selection.head .after }

def deleteLines (editor : Editor) : Editor × Submission :=
  let buffer := editor.sheet.buffer
  let changes := editor.lineBlocks.map fun (first, last) =>
    let start := buffer.lineStart first
    let stop := buffer.lineEnd last
    if last + 1 < buffer.lineCount then ({ start, stop := stop + 1, text := "" } : Change)
    else { start := start - 1, stop, text := "" }
  editor.edit changes .whole fun op =>
    editor.selections.map fun selection => .caret (shift op selection.head .before)

def move (editor : Editor) (motion : Motion) (extend : Bool) : Editor :=
  editor.select (editor.selections.map fun selection =>
    let caret := editor.sheet.move selection motion
    if extend then { caret with anchor := selection.anchor }
    else match selection.isEmpty, motion with
      | false, .left => .caret selection.start
      | false, .right => .caret selection.stop (isBefore := true)
      | _, _ => caret)

/-- Adds a caret above the topmost selection or below the lowest one. -/
def addCaret (editor : Editor) (motion : Motion) : Editor :=
  let all := editor.selections.inOrder.map (·.1)
  let edge := match motion with
    | .up _ => all[0]?
    | _ => all.back?
  match edge with
  | none => editor
  | some edge =>
    let caret := editor.sheet.move edge motion
    if caret.head == edge.head then editor else editor.select (.ofMain caret all)

/-- Selects the word at the caret, or the next place where the selected text appears. -/
def addNextMatch (editor : Editor) : Editor :=
  let buffer := editor.sheet.buffer
  let main := editor.selections.main
  if main.isEmpty then
    let (start, stop) := editor.sheet.wordAround main.head
    editor.select { editor.selections with main := { anchor := start, head := stop } }
  else
    let wanted := buffer.slice main.start main.stop
    let all := editor.selections.inOrder.map (·.1)
    let find (start stop : Nat) : Option Nat :=
      let text := buffer.slice start stop
      match text.splitOn wanted with
      | first :: _ :: _ => some (start + first.length)
      | _ => none
    let after := (all.back?.map (·.stop)).getD 0
    let before := (all[0]?.map (·.start)).getD 0
    match find after buffer.length <|> find 0 before with
    | some start =>
      editor.select (.ofMain { anchor := start, head := start + wanted.length } all)
    | none => editor

/-- The selections to show once `op` has taken back a step that started from `before`. Where typing is
taken away the carets go where it was, because `before` cannot tell which side of someone else's text
at the same place that is. -/
def selectionsAfter (op : Op) (before : Selections) : Selections :=
  let changes := Change.ofOp op
  let all := before.inOrder
  if changes.all (·.text.isEmpty) && all.all (·.1.isEmpty) then
    let places := changes.map fun change => Selection.caret (shift op change.stop .after)
    let index := (all.findIdx? (·.2)).getD 0
    if all.size == 1 then .single (places.back?.getD before.main)
    else if places.size == all.size then .ofMain (places.getD index before.main) places
    else before
  else
    before

/-- Applies the latest step from one stack and puts its inverse on the other. Only the server can take back a decision. -/
def unwind (editor : Editor) (undoing : Bool) : Editor × Submission :=
  let { history, manner, mustSuggest, .. } := editor
  match History.pop (if undoing then history.undo else history.redo) with
  | some (.mine edit selections bundle, rest) =>
    let edit := match mustSuggest, manner with
      | true, .suggest name .. => edit.suggesting name
      | _, _ => edit
    let back := History.steps (editor.takeBack edit) editor.selections bundle editor.beat
    let history := if undoing then { undo := rest, redo := back ++ history.redo }
      else { undo := back ++ history.undo, redo := rest }
    ({ editor.advance edit.op with
      selections := selectionsAfter edit.op selections, stops := [], taken := none, history }.beats, edit)
  | _ => (editor, default)

/-- Takes the last step back if that was a decision about suggestions, or makes the next one again if that is one. The decision comes
along with the revision that it made, if that is known. The rest is up to the server. -/
def reconsider? (editor : Editor) (undoing : Bool) : Option (Editor × Decision × Option Revision) :=
  let { history, .. } := editor
  match History.pop (if undoing then history.undo else history.redo) with
  | some (.decided decision selections revision, rest) =>
    let back := Past.decided decision editor.selections none
    let history := if undoing then { undo := rest, redo := back :: history.redo } else { undo := back :: history.undo, redo := rest }
    some ({ editor with selections, stops := [], taken := none, history }.beats, decision, revision)
  | _ => none

/-- Puts what this person suggests to add into the text again where somebody else suggests to delete it. That does not count as a step
of theirs. An edit that is called `name` does so. -/
def insist (editor : Editor) (which : List SuggestionId) (name : String) : Editor × Submission :=
  let which := Std.HashSet.ofList which
  let (op, brings) := editor.draft.review.foldl (init := (([] : Op), ([] : Review))) fun (op, brings) part => match part with
    | .here count _ => (Op.push op (.retain count), brings)
    | .struck words _ (some own) =>
      if which.contains own.id then (Op.push op (.insert words), .here words.length (some own) :: brings) else (op, brings)
    | .struck .. => (op, brings)
  if brings.isEmpty then (editor, default)
  else (editor.receive op.reverse, { op := op.reverse, manner := .suggest name false brings.reverse })

/-- Takes back what this person suggests themselves. That is an edit like any other, which only suggests something, called `name`. If
it takes back several suggestions, it belongs to none of them. -/
def withdraw (editor : Editor) (which : List SuggestionId) (name : String) : Editor × Submission :=
  let isIt : Suggestion → Bool := let which := Std.HashSet.ofList which; fun suggestion => which.contains suggestion.id
  let { draft := { review, .. }, selections, history, .. } := editor
  let (op, _) := review.reject fun id => isIt { id, time := 0 }
  let brings := review.flatMap fun
    | .struck words suggestion added => if isIt suggestion && !added.any isIt then [.here words.length added] else []
    | .here .. => []
  let edit : Submission := { op, manner := .suggest name false (if which.length > 1 then Review.apart :: brings else brings) }
  let history := history.record (editor.takeBack edit) selections .whole editor.beat none
  ({ editor.advance op with selections := selections.follow op, stops := [], taken := none, history }.beats, edit)

/-- Ends a composition by typing its text. -/
def commit (editor : Editor) : Editor × Submission :=
  match editor.composition with
  | none => (editor, default)
  | some { start, stop, text, .. } =>
    let editor := { editor with composition := none }
    let { main, .. } := editor.selections
    if text.isEmpty && start == stop then (editor, default)
    else editor.type { back := main.start - start, ahead := stop - main.stop, text }

/-- Starts a composition at the main selection. `window` is what the text area holds. -/
def compose (editor : Editor) (window : InputWindow) : Editor :=
  let main := editor.selections.main
  editor.recompose { start := main.start, stop := main.stop, window, sheet := editor.sheet }

/-- Updates the composed text from the text area and the caret inside it. -/
def composing (editor : Editor) (value : String) (caret : Nat) : Editor :=
  match editor.composition with
  | none => editor
  | some composition =>
    let typed := composition.window.typed value caret
    let { main, .. } := editor.selections
    let kept := composition.window.before.length - typed.back
    (editor.recompose { composition with
      start := main.start - typed.back, stop := main.stop + typed.ahead, text := typed.text
      caret := min (caret - kept) typed.text.length }).beats

def performSettled (editor : Editor) : Action → Editor × Submission
  | .input typed => editor.type typed
  | .paste text =>
    editor.editEach .whole fun selection =>
      .caretAfter { start := selection.start, stop := selection.stop, text }
  | .newline => editor.newline
  | .erase motion => editor.erase motion
  | .indent => (editor.toStop?.map (·, default)).getD editor.indent
  | .outdent => editor.outdent
  | .toggleComment => editor.toggleComment
  | .wrap opening closing => editor.wrap opening closing
  | .moveLines up => editor.moveLines up
  | .copyLines => editor.copyLines
  | .deleteLines => editor.deleteLines
  | .move motion extend => (editor.move motion extend, default)
  | .addCaret motion => (editor.addCaret motion, default)
  | .addNextMatch => (editor.addNextMatch, default)
  | .selectAll => (editor.select (.single { anchor := 0, head := editor.sheet.length }), default)
  | .selectLine =>
    (editor.select (editor.selections.map fun selection =>
      let buffer := editor.sheet.buffer
      { anchor := buffer.lineStart (buffer.lineAt selection.start)
        head := min buffer.length (buffer.lineEnd (buffer.lineAt selection.stop) + 1) }), default)
  | .selectOne =>
    if editor.selections.others.isEmpty then (editor.select (.single (.caret editor.selections.main.head)), default)
    else (editor.select (.single editor.selections.main), default)
  | .undo => editor.unwind true
  | .redo => editor.unwind false

def perform (editor : Editor) (action : Action) : Editor × Submission :=
  if editor.composition.isSome then editor.inTurn (·.commit) (·.performSettled action) else editor.performSettled action

/-- The text a drag selects around `position`. -/
def grab (editor : Editor) (position : Nat) (grain : Grain) (isBefore : Bool := false) : Selection :=
  let buffer := editor.sheet.buffer
  match grain with
  | .character => .caret position isBefore
  | .word =>
    let (start, stop) := editor.sheet.wordAround position
    { anchor := start, head := stop }
  | .line =>
    let line := buffer.lineAt position
    { anchor := buffer.lineStart line, head := min buffer.length (buffer.lineEnd line + 1) }

/-- What the person is at: the selected text, or else the word or command at the caret. -/
def subject (editor : Editor) : Nat × Nat :=
  let { sheet, selections := { main, .. }, .. } := editor
  if !main.isEmpty then (main.start, main.stop)
  else
    let (start, stop) := sheet.wordAround main.head
    (if start > 0 && sheet.buffer.char? (start - 1) == some '\\' then start - 1 else start, stop)

/-- Starts selecting at `position`, which can be before what is struck out there. With `extend` the selection grows from where it
was, and with `add` it joins the ones there are. -/
def press (editor : Editor) (position : Nat) (grain : Grain) (extend add : Bool) (isBefore : Bool := false) : Editor :=
  let main := editor.selections.main
  if extend then
    { editor.select (.single { anchor := main.anchor, head := position, isBefore }) with
      drag := some (.caret main.anchor, .character) }
  else
    let selection := editor.grab position grain isBefore
    let others := if add then editor.selections.inOrder.map (·.1) else #[]
    { editor.select (.ofMain selection others) with drag := some (selection, grain) }

/-- Selects what a menu at `position` is about: what is selected there already, or else the place itself. -/
def pressForMenu (editor : Editor) (position : Nat) (isBefore : Bool := false) : Editor :=
  let { main, others } := editor.selections
  let isIn (selection : Selection) : Bool := !selection.isEmpty && selection.start ≤ position && position ≤ selection.stop
  if isIn main then editor
  else editor.select <| match others.find? isIn with
    | some selection => .ofMain selection (others.push main)
    | none => .single (.caret position isBefore)

/-- Continues a drag to `position`. -/
def dragTo (editor : Editor) (position : Nat) (isBefore : Bool := false) : Editor :=
  match editor.drag with
  | none => editor
  | some (origin, grain) =>
    let reached := editor.grab position grain isBefore
    let main : Selection := if reached.start < origin.start then
        { anchor := origin.stop, head := reached.start }
      else { anchor := origin.start, head := max origin.stop reached.stop, isBefore }
    { editor with selections := .ofMain main editor.selections.others }

/-- The selected text, one selection per line, or the whole lines when nothing is selected. -/
def copied (editor : Editor) : String :=
  let buffer := editor.sheet.buffer
  let all := editor.selections.inOrder.map (·.1)
  if all.all (·.isEmpty) then
    String.join (editor.lineBlocks.map fun (first, last) =>
      buffer.slice (buffer.lineStart first) (buffer.lineEnd last) ++ "\n").toList
  else
    "\n".intercalate (all.filter (!·.isEmpty) |>.map fun selection =>
      buffer.slice selection.start selection.stop).toList

end Editor

end Web

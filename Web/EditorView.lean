import Collab.Span
import Web.Editor
import Web.Fingertip
import Web.Html
import Web.Palette
import Web.TexLog

/-!
Draws an editor. Only the rows in view are on the page. Everything stands on a grid, so positions are
given in `ch`, the width of one cell of the editor's font.
-/

namespace Web

/-- Where someone asks for the browser's menu. -/
structure Asked where
  /-- The row under the pointer. It can be below the text. -/
  row : Nat
  /-- The position closest to the pointer. -/
  position : Nat
deriving BEq, Repr, Inhabited

/-- How the editor is shown on screen. Sizes are in pixels. -/
structure Frame where
  /-- The width of a cell, which is measured once the font is known. -/
  cell : Float := 8.4
  top : Float := 0
  width : Float := 0
  height : Float := 0
  focused : Bool := false
  /-- The text area is there then, because only over it the browser's menu can cut, copy and paste. -/
  asked : Option Asked := none
deriving BEq, Repr, Inhabited

namespace Frame

def rowHeight : Nat := 22

/-- Rows drawn beyond each edge, so that fast scrolling does not show a gap. -/
def spare : Nat := 12

/-- Cells left of the text: the line number and the room around it. -/
def gutter (lineCount : Nat) : Nat :=
  max 3 (toString lineCount).length + 3

/-- How many cells a row may use. One is kept free for the caret. -/
def columns (frame : Frame) (lineCount : Nat) : Nat :=
  let cells := (frame.width / frame.cell).floor.toUInt64.toNat
  max 20 (cells - gutter lineCount - 3)

/-- The row at a height below the top of the text. -/
def rowAt (y : Float) : Nat := (max 0 y / rowHeight.toFloat).floor.toUInt64.toNat

def firstRow (frame : Frame) : Nat := rowAt frame.top

def rowsInView (frame : Frame) : Nat :=
  (frame.height / rowHeight.toFloat).floor.toUInt64.toNat

end Frame

/-- What the last compile said about a line. -/
structure LineNote where
  /-- The line that the compile named, counted from one. -/
  line : Nat
  /-- Where that line starts now. -/
  position : Nat
  severity : Severity
  message : String
deriving BEq, Repr, Inhabited

inductive EditorEvent where
  | key (key : Key)
  | edited (edit : Edit)
  | composeStart
  | composeEnd (edit : Edit)
  | copy
  | cut
  | paste (text : String) (files : Array File)
  | focus
  | blur
  | scrolled (view : View)
  | hold (pointer : Pointer)
  | press (pointer : Pointer)
  | drag (pointer : Pointer)
  | release
  | touch (touching : Touching)
  /-- Does what a key stands for that the keyboard on the screen lacks. -/
  | perform (action : Action)
  | askPaste
  | closeKeyboard
  /-- Something is being dragged over the text. -/
  | hover (pointer : Pointer)
  | drop (pointer : Pointer) (text : String) (files : Array File)
  /-- Something was picked from the list at the caret. -/
  | take (index : Nat)
  /-- Asks what can be done here, with the other button of the mouse or with a key. -/
  | openMenu (pointer : Pointer)
  /-- The browser has selected this much of the text area on its own, as its menu does, and a right click on a Mac. -/
  | selected (start stop : Nat)

namespace EditorView

variable {μ : Type}

open Html Attribute

/-- A distance in cells. -/
def cells (count : Nat) : String := s!"{count}ch"

def pixels (count : Nat) : String := s!"{count}px"

def className : Highlight.Style → String
  | .text => ""
  | .command => "t-command"
  | .keyword => "t-keyword"
  | .environment => "t-environment"
  | .reference => "t-reference"
  | .math => "t-math"
  | .delimiter => "t-delimiter"
  | .brace => "t-brace"
  | .symbol => "t-symbol"
  | .comment => "t-comment"
  | .verbatim => "t-verbatim"
  | .heading => "t-heading"
  | .struck => "t-struck"

/-- Puts something in place of the characters that have no picture of their own. Tabs stay. -/
def visible (text : String) : String :=
  text.map fun c => if c == '\n' then '↵' else if c.toNat < 0x20 && c != '\t' then Char.ofNat (0x2400 + c.toNat) else c

/-- The part of a row between two byte offsets. Clusters that do not fill exactly one cell get a box of
the right width, which keeps everything after them on the grid. -/
def piece (line : String) (specials : Array Special) (style : Highlight.Style) (start stop : Nat) :
    Array (Html μ) :=
  let plain (out : Array (Html μ)) (start stop : Nat) : Array (Html μ) :=
    if start ≥ stop then out
    else
      let text := Text.between line start stop
      out.push (if style == .text then .text text else textIn "span" #[cls (className style)] text)
  let (out, start) := specials.foldl (init := ((#[] : Array (Html μ)), start)) fun (out, start) special =>
    if special.startByte < start || special.startByte ≥ stop then (out, start)
    else
      let text := Text.between line special.startByte special.stopByte
      let box := textIn "span" #[cls s!"box {className style}", .style "width" (cells special.cells)]
        (if text == "\t" then "" else visible text)
      ((plain out start special.startByte).push box, special.stopByte)
  plain out start stop

/-- The coloured text of one row. -/
def rowContent (line : String) (tokens : Array Highlight.Token) (row : Row) : Array (Html μ) :=
  (tokens.foldl (init := ((#[] : Array (Html μ)), 0)) fun (out, start) token =>
    let from_ := max start row.startByte
    let to := min token.stop row.stopByte
    (if from_ < to then out ++ piece line row.specials token.style from_ to else out, token.stop)).1

/-- A rectangle behind or over the text, from one cell to another in a row. -/
def mark (name : String) (more : Array (Attribute μ)) (row start stop : Nat) : Html μ :=
  div (#[cls name, .style "top" (pixels (row * Frame.rowHeight)), .style "left" (cells start),
    .style "width" (cells (stop - start))] ++ more) #[]

/-- One line that is at least partly in view. -/
structure Drawn where
  line : Nat
  /-- The position of its first character. -/
  start : Nat
  text : String
  /-- The same with what is struck out in it. -/
  shown : ShownLine
  /-- The row of the document that its first row is. -/
  firstRow : Nat
  rows : Array Row
  info : LineInfo

/-- The position after its last character. -/
def Drawn.stop (drawn : Drawn) : Nat := drawn.start + drawn.text.length

/-- A part of a line that somebody suggests to delete or to add. It goes from one byte offset to another in the line as it shows. -/
structure Proposed where
  start : Nat
  stop : Nat
  isStruck : Bool
  author : Collab.UserId

def Drawn.proposed (drawn : Drawn) (suggested : Suggested) : Array Proposed :=
  let { shown, start, .. } := drawn
  let struck := shown.inlays.map fun one =>
    { start := one.startByte, stop := one.stopByte, isStruck := true, author := one.id.author }
  let added := (suggested.addedIn start drawn.stop).filterMap fun one =>
    let byteOf (position : Nat) (isBefore : Bool) : Nat := Text.advance shown.text 0 (shown.placeOf (position - start) isBefore)
    let (from_, to) := (byteOf one.start false, byteOf (min one.stop drawn.stop) true)
    if from_ < to then some { start := from_, stop := to, isStruck := false, author := one.id.author } else none
  if added.isEmpty then struck else (struck ++ added).qsort (·.start < ·.start)

/-- The coloured text of one row, with what somebody suggests in elements of their own. -/
def rowOf (drawn : Drawn) (proposed : Array Proposed) (tokens : Array Highlight.Token) (row : Row) : Array (Html μ) :=
  let content (start stop : Nat) : Array (Html μ) :=
    rowContent drawn.shown.text tokens { row with startByte := start, stopByte := stop }
  if proposed.isEmpty then content row.startByte row.stopByte
  else
    let first := ((#[] : Array (Html μ)), row.startByte)
    let (out, start) := proposed.foldl (init := first) fun (out, passed) { start, stop, isStruck, author } =>
      let start := max start passed
      let stop := min stop row.stopByte
      if stop ≤ start then (out, passed)
      else
        let (kind, deed) := if isStruck then ("del", "delete") else ("ins", "add")
        let who := #[.style "--person" (Palette.person author), title s!"{author} suggests to {deed} this"]
        ((out ++ content passed start).push (node kind who (content start stop)), stop)
    out ++ content start row.stopByte

/-- The lines that rows `first` to `last` belong to. -/
def drawnLines (sheet : Sheet) (first last : Nat) : Array Drawn :=
  let { buffer, lines, suggested } := sheet
  let first := min first last
  let (line, within) := lines.lineAtRow first
  let count := (lines.lineAtRow last).1 + 1 - line
  let infos := lines.infos line count
  ((buffer.lines line count).foldl (init := (#[], first - within, buffer.lineStart line)) fun (drawn, row, position) text =>
    let index := drawn.size
    let shown := ShownLine.of text (suggested.struckIn position (position + text.length))
    let rows := shown.rows lines.columns
    (drawn.push { line := line + index, start := position, text, shown, firstRow := row, rows, info := infos.getD index default },
      row + rows.size, position + text.length + 1)).1

/-- Rectangles over what shows of a line between two places in it. The one after its end is its line break, which shows as half a cell
more. -/
def marksIn (name : String) (drawn : Drawn) (first last from_ to : Nat) (more : Array (Attribute μ) := #[]) : Array (Html μ) :=
  (drawn.rows.foldl (init := (#[], 0)) fun (out, index) row =>
    let number := drawn.firstRow + index
    let isLast := index + 1 == drawn.rows.size
    let covered := from_ ≤ row.stop && to ≥ row.start && (isLast || from_ < row.stop) && to > row.start ||
      (row.start == row.stop && from_ ≤ row.start && to > row.stop)
    if number < first || number > last || !covered then (out, index + 1)
    else
      let left := row.cellAt (max from_ row.start)
      let right := row.cellAt (min to row.stop)
      let right := if isLast && to > row.stop then right + 1 else right
      (if right > left then out.push (mark name more number left right) else out, index + 1)).1

/-- Rectangles over the characters from `start` to `stop`, and over what is struck out between them. -/
def marksOver (name : String) (lines : Array Drawn) (first last start stop : Nat) (more : Array (Attribute μ) := #[]) :
    Array (Html μ) :=
  lines.foldl (init := #[]) fun out drawn =>
    if stop < drawn.start || start > drawn.stop then out
    else
      let from_ := if start < drawn.start then 0 else drawn.shown.placeOf (start - drawn.start)
      let to := if drawn.stop < stop then drawn.shown.placeOf drawn.text.length + 1
        else drawn.shown.placeOf (stop - drawn.start) (isBefore := true)
      out ++ marksIn name drawn first last from_ to more

/-- The row and cell of a caret, unless it is out of view. After spaces that hang past the edge it stays
at the edge. -/
def caretAt (lines : Array Drawn) (columns position : Nat) (isBefore : Bool := false) : Option (Nat × Nat) := do
  let drawn ← lines.find? fun drawn => drawn.start ≤ position && position ≤ drawn.stop
  let place := drawn.shown.placeOf (position - drawn.start) isBefore
  let index := Layout.rowOf drawn.rows place
  let row ← drawn.rows[index]?
  return (drawn.firstRow + index, min (row.cellAt place) (max columns row.indent))

/-- Marks for words of a line, which are given as byte offsets and in order. -/
def marksFor (name : String) (drawn : Drawn) (first last : Nat) (words : Array (Nat × Nat)) : Array (Html μ) :=
  (words.foldl (init := (#[], 0, drawn.start)) fun (out, index, position) (start, stop) =>
    let from_ := position + (Text.between drawn.text index start).length
    let to := from_ + (Text.between drawn.text start stop).length
    (out ++ marksOver name #[drawn] first last from_ to, stop, to)).1

/-- What tells how much of the text is in view. -/
private def watch (tell : EditorEvent → μ) : Array (Attribute μ) :=
  #[.known "scroller", onView .scroll fun view => tell (.scrolled view), onView .resize fun view => tell (.scrolled view)]

/-- Lays the text area over the page so that the same word is under the pointer, because a right click on a Mac selects the word there.
It is large enough to hold its text without scrolling. -/
private def over (window : InputWindow) (sheet : Sheet) (asked : Asked) : Array (Attribute μ) :=
  let { row, cell, .. } := sheet.place asked.position
  let lines := window.value.splitOn "\n"
  let before := (window.value.take (window.offsetOf asked.position)).copy.splitOn "\n"
  let (narrow, wide) := Layout.widthInField (before.getLastD "")
  let top : Int := row + 1 - before.length - asked.row
  let widest := lines.foldl (init := 0) fun widest line =>
    let (narrow, wide) := Layout.widthInField line
    max widest (narrow + 2 * wide)
  #[.style "left" s!"calc({(cell : Int) - narrow}ch - {wide}em)", .style "top" s!"{top * Frame.rowHeight}px",
    .style "width" s!"calc(100% + {cells widest})", .style "height" (pixels (max lines.length (1 - top).toNat * Frame.rowHeight))]

/-- The text area that takes the keys. `place` has the styles that put it somewhere else than at the caret. -/
private def input (window : InputWindow) (canWrite : Bool) (tell : EditorEvent → μ) (place : Array (Attribute μ) := #[]) : Html μ :=
  node "textarea" (place ++ #[cls "input", .known "input", label "Source", .attribute "autocomplete" "off",
      .attribute "autocapitalize" "off", .attribute "autocorrect" "off", .attribute "spellcheck" "false",
      .attribute "wrap" "off", aria "autocomplete" "list", aria "controls" "offers", aria "activedescendant" "offer",
      .value window.value,
      onKey fun key => some (tell (.key key)),
      onEdit .input fun edit => tell (.edited edit),
      onEvent .compositionStart (tell .composeStart),
      onEdit .compositionEnd fun edit => tell (.composeEnd edit),
      .on .select (fun
        | .edit { value, selectionStart, selectionStop, .. } =>
          let isNews := value == window.value && (selectionStart, selectionStop) != window.range
          if isNews then some (tell (.selected selectionStart selectionStop)) else none
        | _ => none),
      onEvent .copy (tell .copy), onEvent .cut (tell .cut),
      .on .paste (fun
        | .transfer _ pasted files => some (tell (.paste pasted files))
        | _ => none),
      onEvent .focus (tell .focus), onEvent .blur (tell .blur)] ++
      if canWrite then #[] else #[.attribute "readonly" ""])
    #[]

/-- The place for a text that is on its way. It can have the keys before the text is there, and keeps them then. -/
def waiting (tell : EditorEvent → μ) : Html μ :=
  div (#[cls "editor"] ++ watch tell)
    #[(div #[cls "paper", .known "paper"] #[(div #[cls "input-place"] #[input {} (canWrite := false) tell]).keyed "input"]).keyed "paper"]

/-- Someone else's caret. -/
structure Caret where
  user : Collab.UserId
  position : Nat
  /-- Changes whenever their name has to show for a while. -/
  beat : Nat
deriving BEq, Repr, Inhabited

/-- `wrong` finds the misspelled words of a line. `tints` finds the words between two positions that somebody has commented on, and
tells whether the person is at that comment. `isHere` tells whether they are at a suggestion. `offered` is the list at the caret, if
there is one. What is being dragged would go below the line at `landing`. -/
def view (editor : Editor) (peers : Array Caret) (frame : Frame) (window : InputWindow) (notes : Array LineNote)
    (matches_ : Array (Nat × Nat)) (current : Option Nat) (wrong : Drawn → Array (Nat × Nat))
    (tints : Nat → Nat → Array (Collab.Span × Bool)) (isHere : Collab.SuggestionId → Bool) (canWrite : Bool)
    (landing : Option Nat) (finger : Fingertip) (offered : Option (Html μ)) (tell : EditorEvent → μ) : Html μ :=
  let sheet := editor.shown
  let rowCount := sheet.rowCount
  let first := frame.firstRow - Frame.spare
  let last := min (rowCount - 1) (frame.firstRow + frame.rowsInView + Frame.spare)
  let lines := drawnLines sheet first last
  let gutter := Frame.gutter sheet.lines.lineCount
  let caretPosition := editor.shownCaret
  let caretPlace := caretAt lines sheet.lines.columns caretPosition editor.caretIsBefore
  let main := editor.selections.main
  let noted (line : Drawn) : Option LineNote :=
    let here := notes.filter fun note =>
      let position := editor.shownPosition note.position
      note.severity != .layout && line.start ≤ position && position ≤ line.stop
    here.find? (·.severity == .error) <|> here[0]?

  let rows := lines.foldl (init := (#[] : Array (Html μ))) fun out drawn =>
    let tokens := drawn.shown.tokens (Highlight.tokens sheet.lines.language drawn.text drawn.info.state)
    let proposed := drawn.proposed sheet.suggested
    let numbered := drawn.shown.firstRow drawn.rows
    let note := noted drawn
    let isCurrent := drawn.start ≤ caretPosition && caretPosition ≤ drawn.stop
    (drawn.rows.foldl (init := (out, 0)) fun (out, index) row =>
      let number := drawn.firstRow + index
      if number < first || number > last then (out, index + 1)
      else
        let isFirst := index == numbered
        let kind := classes [("row", true), ("first", isFirst), ("current", isCurrent),
          ("has-error", isFirst && note.any (·.severity == .error)),
          ("has-warning", isFirst && note.any (·.severity == .warning))]
        let indent := if row.indent > 0 then #[.style "padding-left" (cells row.indent)] else #[]
        let said := match note with
          | some note => if isFirst then #[title note.message] else #[]
          | none => #[]
        let attributes := #[kind] ++ indent ++ said
        (out.push ((div attributes (rowOf drawn proposed tokens row)).keyed s!"{drawn.info.id}.{index}"),
          index + 1)).1
  let firstDrawn := max first ((lines[0]?.map (·.firstRow)).getD 0)
  let linesAbove := match lines[0]? with
    | some drawn => if drawn.firstRow + drawn.shown.firstRow drawn.rows < first then drawn.line + 1 else drawn.line
    | none => 0

  let currentLine := match caretPlace, main.isEmpty with
    | some _, true =>
      match lines.find? fun drawn => drawn.start ≤ caretPosition && caretPosition ≤ drawn.stop with
      | some drawn => #[(div #[cls "current-line", .style "top" (pixels (drawn.firstRow * Frame.rowHeight)),
          .style "height" (pixels (drawn.rows.size * Frame.rowHeight))] #[]).keyed "current"]
      | none => #[]
    | _, _ => #[]
  let found := matches_.foldl (init := (#[], 0)) fun (out, index) (start, stop) =>
    let name := if current == some index then "match chosen" else "match"
    (out ++ marksOver name lines first last (editor.shownPosition start) (editor.shownPosition stop), index + 1)
  let selected := editor.selections.inOrder.flatMap fun (selection, _) =>
    if selection.isEmpty || editor.composition.isSome then #[]
    else marksOver "selected" lines first last selection.start selection.stop
  let composed := match editor.composition with
    | some composition =>
      marksOver "composed" lines first last composition.start (composition.start + composition.text.length)
    | none => #[]

  let misspelled := lines.flatMap fun drawn => marksFor "misspelled" drawn first last (wrong drawn)
  let (top, bottom) := ((lines[0]?.map (·.start)).getD 0, (lines.back?.map (·.stop)).getD 0)
  let tinted := (tints top bottom).flatMap fun ({ start, stop }, isHere) =>
    marksOver (if isHere then "tint here" else "tint") lines first last (editor.shownPosition start) (editor.shownPosition stop)
  let kind (name : String) (id : Collab.SuggestionId) : String := if isHere id then s!"{name} here" else name
  let person (id : Collab.SuggestionId) : Array (Attribute μ) := #[.style "--person" (Palette.person id.author)]
  let added := (sheet.suggested.addedIn top bottom).flatMap fun one =>
    marksOver (kind "added" one.id) lines first last one.start one.stop (person one.id)
  let struck := lines.flatMap fun drawn => drawn.shown.inlays.flatMap fun one =>
    marksIn (kind "struck" one.id) drawn first last one.start one.stop (person one.id)

  let caretStyle (row cell : Nat) : Array (Attribute μ) :=
    #[.style "top" (pixels (row * Frame.rowHeight)), .style "left" (cells cell)]
  let own := if editor.composition.isSome then #[(caretPosition, editor.caretIsBefore)]
    else editor.selections.inOrder.map fun (selection, _) => (selection.head, selection.headIsBefore)
  let carets := own.filterMap fun (position, isBefore) =>
    (caretAt lines sheet.lines.columns position isBefore).map fun (row, cell) =>
      div (#[cls (if editor.beat % 2 == 0 then "caret even" else "caret odd")] ++ caretStyle row cell) #[]
  let others := peers.filterMap fun caret =>
    (caretAt lines sheet.lines.columns (editor.shownPosition caret.position)).map fun (row, cell) =>
      let kind := classes [("peer", true), ("below", row == 0), ("even", caret.beat % 2 == 0),
        ("odd", caret.beat % 2 == 1)]
      (div (#[kind, .style "--person" (Palette.person caret.user)] ++ caretStyle row cell)
        #[textIn "span" #[cls "peer-name"] caret.user]).keyed s!"{caret.user}"

  let landing := landing.bind (caretAt lines sheet.lines.columns ·) |>.toArray.map fun (row, _) =>
    (div #[cls "landing", .style "top" (pixels ((row + 1) * Frame.rowHeight))] #[]).keyed "landing"
  let landings : Array (Attribute μ) := if canWrite then #[
      onPointer .dragOver fun pointer => tell (.hover pointer),
      .on .drop fun
        | .transfer (some pointer) dropped files => some (tell (.drop pointer dropped files))
        | _ => none]
    else #[]

  let inputPlace := match frame.asked with
    | some asked =>
      div #[cls "input-place asked", .style "top" (pixels (asked.row * Frame.rowHeight))]
        #[input window canWrite tell (over window sheet asked)]
    | none =>
      let (row, cell) := caretPlace.getD (0, 0)
      div (#[cls "input-place"] ++ caretStyle row cell) #[input window canWrite tell]
  div (#[classes [("editor", true), ("focused", frame.focused)]] ++ watch tell)
    (#[(div (#[cls "paper", .known "paper", .style "--gutter" (cells gutter),
        .style "height" (pixels (rowCount * Frame.rowHeight + (frame.height * 0.6).floor.toUInt64.toNat)),
        onPointer .pointerDown fun pointer => tell (.hold pointer),
        onPointer .mouseDown fun pointer => tell (.press pointer),
        onPointer .contextMenu fun pointer => tell (.openMenu pointer),
        .on .pointerMove (fun
          | .pointer pointer => if pointer.buttons == 1 then some (tell (.drag pointer)) else none
          | _ => none),
        onEvent .pointerUp (tell .release), onEvent .pointerCancel (tell .release),
        -- A tap only presses once the finger is gone.
        .on .mouseUp fun _ => if editor.drag.isSome then some (tell .release) else none] ++
        Fingertip.watch finger.heeds (tell ∘ .touch) ++ landings)
      #[(div #[cls "marks"] (currentLine ++ tinted ++ added ++ struck ++ found.1 ++ selected ++ composed ++ misspelled)).keyed "marks",
        (div #[cls "rows", .style "top" (pixels (firstDrawn * Frame.rowHeight)),
          .style "counter-reset" s!"line {linesAbove}"] rows).keyed "rows",
        (div #[cls "carets"] (others ++ carets ++ landing)).keyed "carets",
        inputPlace.keyed "input"]).keyed "paper"] ++
      (offered.map (·.keyed "offers")).toArray)

end EditorView

end Web

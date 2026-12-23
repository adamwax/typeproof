import Svg.Fonts
import Svg.Paint
import Svg.Signs

/-!
# Rows of letters

Sets letters next to each other in the fonts of their styles, and says the same for LaTeX, which has fonts of its own.
-/

namespace Svg

open Font.OpenType (Word PlacedGlyph)
open Pdf (Matrix Rectangle Color)

/-- A letter with what a drawing says of it alone. -/
structure Letter where
  char : Char
  /-- The number of its style. -/
  style : Nat
  /-- Where attributes put it, and how far they move and turn it. -/
  x? : Option Float := none
  y? : Option Float := none
  dx? : Option Float := none
  dy? : Option Float := none
  turn? : Option Float := none
  /-- How far above the line it stands. -/
  rise : Float := 0
  /-- How long the text has to be that it's in, and whether letters get wider for that instead of the space between them. -/
  length? : Option (Float × Bool) := none
  /-- The number of the path that it goes along. -/
  trail? : Option Nat := none
deriving Inhabited

/-! ## Setting -/

/-- Letters of one style and font, next to each other. -/
structure Run where
  font : Nat
  style : Nat
  word : Word
  /-- Maps a space whose unit is the font's size to the one that lengths are in. -/
  place : Matrix
  /-- How far it reaches from its start to where the next letter would be, in that space. -/
  length : Float

/-- Adds space after each letter, and more after each space. -/
private def spaced (word : Word) (each perSpace : Float) : Word :=
  if each == 0 && perSpace == 0 then word
  else
    let (glyphs, shift, _) := word.glyphs.foldl (init := (#[], 0.0, none)) fun
      ((glyphs, shift, before?) : Array PlacedGlyph × Float × Option PlacedGlyph) glyph =>
        let shift := match before? with
          | some before => if before.cluster == glyph.cluster then shift
            else shift + each + if word.text[before.cluster]? == some 32 then perSpace else 0
          | none => shift
        (glyphs.push { glyph with x := glyph.x + shift.round.toInt64.toInt }, shift, some glyph)
    { word with glyphs, width := word.width + (shift + each).round.toInt64.toInt }

/-- The letters of a word, each with how far it is from the word's start. What belongs together stays so, such as a letter and its
accent. -/
private def parted (word : Word) : Array (Int × Word) :=
  let groups := word.glyphs.foldl (init := #[]) fun (groups : Array (PlacedGlyph × Array PlacedGlyph)) glyph =>
    match groups.back? with
    | some (first, others) => if first.cluster == glyph.cluster then groups.pop.push (first, others.push glyph)
      else groups.push (glyph, #[glyph])
    | none => #[(glyph, #[glyph])]
  let cluster? (index : Nat) : Option Nat := groups[index]?.map (·.1.cluster)
  groups.mapIdx fun index ({ x, cluster, .. }, glyphs) =>
    /- In Arabic, the letter before it comes after it in the text. -/
    let beside := [cluster? (index + 1), if index == 0 then none else cluster? (index - 1)].filterMap id
    let stop := (beside.find? (· > cluster)).getD word.text.size
    (x, { word with
      text := word.text.extract cluster stop, width := (groups[index + 1]?.elim word.width (·.1.x)) - x
      glyphs := glyphs.map fun glyph => { glyph with x := glyph.x - x, cluster := 0 } })

/-- Sets letters that stand in a row from the origin on. Returns where the next one would start, too. If they go along a path, each
is alone in its run. -/
def setRow (styles : Array Style) (letters : Array Letter) (more : Float) : DrawM (Array Run × Float) := do
  let mut runs := #[]
  let mut (x, y) := (0.0, 0.0)
  let mut index := 0
  let mut fonts := Array.replicate letters.size 0
  for style in (letters.map (·.style)).toList.eraseDups do
    let own := (Array.range letters.size).filter (letters[·]!.style == style)
    let found ← fontsFor (styles.getD style {}) (own.map (letters[·]!.char))
    for place in own, font in found do fonts := fonts.set! place font
  while index < letters.size do
    let first := letters[index]!
    let font := fonts[index]!
    let mut stop := index + 1
    while h : stop < letters.size do
      let next := letters[stop]
      let isMoved := [next.dx?, next.dy?, next.turn?, first.turn?].any (·.any (· != 0))
      if next.style != first.style || fonts[stop]! != font || isMoved then break
      stop := stop + 1
    x := x + first.dx?.getD 0
    y := y + first.dy?.getD 0
    let style := styles.getD first.style {}
    if let some { opened := { font := sized, .. }, .. } := (← get).fonts[font]? then
      let unit := style.fontSize / (.ofInt sized.size)
      let word := sized.word ((letters.extract index stop).map (·.char.val))
      let word := spaced word ((style.letterSpacing + more) / unit) (style.wordSpacing / unit)
      let height (length : Int) : Float := .ofInt length * unit
      let down := match style.baseline with
        | .alphabetic => 0
        | .middle => height (sized.parameters.getD 4 0) / 2
        | .central => (height sized.height - height sized.depth) / 2
        | .hanging => 0.8 * height sized.height
        | .top => height sized.height
        | .bottom => -height sized.depth
      let place := .scale style.fontSize (-style.fontSize) * rotation (first.turn?.getD 0) * .translate x (y + down - first.rise)
      let size := Float.ofInt sized.size
      for (start, word) in if first.trail?.isSome then parted word else #[(0, word)] do
        let place := .translate (.ofInt start / size) 0 * place
        runs := runs.push { font, style := first.style, word, place, length := .ofInt word.width / size }
      x := x + height word.width
    index := stop
  return (runs, x)

/-- Whether there are boxes in the places of letters that its font lacks. -/
private def Run.hasBoxes (run : Run) : Bool := run.word.glyphs.any (·.id == 0)

/-- Shows letters that have been set, as their styles say. -/
def showRuns (draw : Draw) (styles : Array Style) (runs : Array Run) : DrawM (Array Item) := do
  let { matrix, isStencil, forLatex, .. } ← read
  let { fonts, .. } ← get
  if !forLatex then
    let lacking := (runs.filter (·.hasBoxes)).flatMap fun { font, word, .. } =>
      word.text.filter fun char => fonts[font]?.any (·.opened.font.glyph char == 0)
    modify fun state => { state with boxes := (state.boxes ++ lacking).toList.eraseDups.toArray }
  let box := Thunk.mk fun _ => runs.foldl (init := none) fun area run =>
    Area.union area (fonts[run.font]?.map fun font => inkOf font run.word run.place)
  let mut items := #[]
  for run in runs do
    let some font := fonts[run.font]? | continue
    let style := styles.getD run.style {}
    let place := run.place * matrix
    let ink := inkOf font run.word place
    if isStencil then
      if style.isVisible then items := items.push (.word run.font run.word place ink (some (.solid {})))
      continue
    let paint? ← withReader ({ · with style }) do
      if style.isVisible then paintOf draw (style.fill?.getD (.color {})) style.fillOpacity box else pure none
    let line? ← withReader ({ · with style }) do
      if style.isVisible && style.pen.width > 0 then paintOf draw style.stroke style.strokeOpacity box else pure none
    let pen? := line?.map ({ style.pen with nib := matrix }, ·)
    items := items.push (.word run.font run.word place ink paint?)
    if pen?.isSome then items := items.push (.shape ((outline font run.word).transform place) .nonzero none pen?)
    if paint?.isSome || pen?.isSome then
      let bar (low high : Float) : Item :=
        .shape (({ left := 0, low, right := run.length, high } : Rectangle).path.transform place) .nonzero paint? pen?
      if style.isUnderlined then items := items.push (bar (-0.15) (-0.1))
      if style.isStruck then items := items.push (bar 0.25 0.3)
  return items

/-! ## Lines for LaTeX -/

/-- Whether there is something to see of a letter. -/
def Letter.isSeen (styles : Array Style) (letter : Letter) : Bool :=
  let style := styles.getD letter.style {}
  let isPainted := match style.fill? with
    | some .none => style.stroke != .none
    | some .current => style.color.alpha > 0
    | _ => true
  letter.char != ' ' && style.isVisible && style.fontSize > 0 && isPainted

/-- The colour that letters have if the drawing says so. A gradient has none. -/
private def colorOf (style : Style) : Option Color :=
  let color? : Ink → Option Color
    | .color color => some color
    | .current => some style.color
    | _ => none
  match style.fill? with
  | some .none => color? style.stroke
  | fill? => fill?.bind color?

/-- Adds a part to a line, or to its last part if both have the same style. -/
private def joined (spans : Array Span) (next : Span) : Array Span :=
  match spans.back? with
  | some last => if { last with text := "" } == { next with text := "" }
    then spans.pop.push { last with text := last.text ++ next.text } else spans.push next
  | none => #[next]

private def spansOf (styles : Array Style) (letters : Array Letter) : Array Span :=
  letters.foldl (init := #[]) fun (spans : Array Span) (letter : Letter) =>
    let style := styles.getD letter.style {}
    joined spans {
      text := .singleton letter.char, isBold := style.weight ≥ 500, isItalic := style.isItalic, isSlanted := style.isSlanted
      color? := colorOf style, shift := if letter.rise > 0 then .above else if letter.rise < 0 then .below else .none }

/-- Letters that have been set in a row, for LaTeX to do it again. Without any, it is an empty line. -/
structure Row where
  letters : Array Letter
  /-- Where its anchor is. -/
  x : Float
  y : Float
  /-- Where its letters end. -/
  stop : Float
  anchor : Anchor
  /-- What was between its text and the one of the row before, if there was only no room left for both in one line. -/
  between? : Option String := none
  /-- See `Label.hold`. -/
  hold : Float := 0

/-- The text of rows beside each other. -/
private def lineOf (styles : Array Style) (rows : Array Row) : Array Span :=
  (rows.foldl (init := (#[], none)) fun ((line, stop?) : Array Span × Option Float) row =>
    let spans := spansOf styles row.letters
    let size := (styles.getD ((row.letters[0]?.map (·.style)).getD 0) {}).fontSize
    let isApart := stop?.any (row.x - · > 0.15 * size)
    let gap := if isApart then (spans.extract 0 1).map ({ · with text := " " }) else #[]
    ((gap ++ spans).foldl joined line, some row.stop)).1

/-- Makes one label of rows that are in lines under each other. If the author has written LaTeX, a line goes on as long as it can,
because it may have been parted in the middle of a formula. -/
private def labelOf (scope : Scope) (styles : Array Style) (lines : Array (Array Row)) : Option Label := do
  let isEmpty (line : Array Row) : Bool := line.all (·.letters.isEmpty)
  let lines := (lines.toList.dropWhile isEmpty).toArray.popWhile isEmpty
  let first ← (← lines[0]?)[0]?
  let last ← (← lines.back?)[0]?
  let style := styles.getD ((first.letters[0]?.map (·.style)).getD 0) {}
  let texts := lines.map (lineOf styles)
  let isLatex := texts.any (·.any (·.isLatex))
  let texts := (lines.zip texts).foldl (init := #[]) fun texts (line, spans) =>
    match texts.back?, (line[0]?.bind (·.between?)).filter fun _ => isLatex with
    | some before, some between =>
      let gap := (before.back?.toArray).map ({ · with text := between })
      texts.pop.push ((gap ++ spans).foldl joined before)
    | _, _ => texts.push spans
  let y := first.y + first.hold * (last.y - first.y)
  return {
    lines := texts, x := scope.matrix.applyX first.x y, y := scope.matrix.applyY first.x y, anchor := first.anchor
    hold := first.hold, angle := scope.matrix.b.atan2 scope.matrix.a * 57.29577951308232, color? := colorOf style
    opacity := if style.fill? == some .none then style.strokeOpacity else style.fillOpacity }

/-- The number of a picture of some letters, unless there is nothing to see, or nothing but a box. -/
private def partOf (style : Style) (letters : List Char) : DrawM (Option Nat) := do
  let { families, weight, isItalic, isSlanted, .. } := style
  let text := String.ofList letters
  let style := { families, weight, isItalic, isSlanted, fontSize := 10 }
  let (runs, width) ← setRow #[style] (letters.toArray.map ({ char := ·, style := 0 })) 0
  let { fonts, parts, .. } ← get
  if runs.any (·.hasBoxes) then return none
  let own := runs.map (·.font)
  if let some known := parts.findIdx? fun part => part.text == text && part.fonts == own then return known
  let items := runs.filterMap fun { font, word, place, .. } => do
    let place := place * .scale 1 (-1)
    return .word font word place (inkOf (← fonts[font]?) word place) (some (.solid {}))
  let some area := Area.union (Area.bound items) (some { left := 0, low := 0, right := width, high := 0 }) | return none
  unless area.width > 0 && area.height > 0 do return none
  modify fun state => { state with parts := state.parts.push { text, fonts := own, items, area } }
  return parts.size

/-- Adds pictures of what the document may be unable to set. -/
private def withParts (styles : Array Style) (letters : Array Letter) (label : Label) : DrawM Label := do
  let texts := (label.lines.flatten.toList.flatMap fun span => Latex.partedByRare span.text.toList).filter (·.2)
  let parts ← (texts.map (·.1)).eraseDups.filterMapM fun text => do
    let style := (letters.find? fun letter => text.head? == some letter.char).elim 0 (·.style)
    return (← partOf (styles.getD style {}) text).map (String.ofList text, ·)
  return { label with parts }

/-- Puts rows under each other into one label, so that LaTeX keeps them apart by the size of its own font. -/
def labelsOf (styles : Array Style) (rows : Array Row) : DrawM (Array Label) := do
  let scope ← read
  let groups := rows.foldl (init := #[]) fun (groups : Array (Array (Array Row))) row =>
    let size := (styles.getD ((row.letters[0]?.map (·.style)).getD 0) {}).fontSize
    let near (one other : Float) (most : Float) : Bool := (one - other).abs ≤ most * size
    let before? := do
      let line ← (← groups.back?).back?
      return (← line[0]?, ← line.back?)
    match before? with
    | some (first, last) =>
      if row.anchor == first.anchor && near row.x first.x 0.05 && last.y < row.y && row.y - last.y < 4 * size then
        groups.modify (groups.size - 1) (·.push #[row])
      else if row.anchor == .start && near row.y last.y 0.05 && near row.x last.stop 0.5 then
        groups.modify (groups.size - 1) fun lines => lines.modify (lines.size - 1) (·.push row)
      else groups.push #[#[row]]
    | none => groups.push #[#[row]]
  groups.filterMapM fun lines => do
    let some label := labelOf scope styles lines | return none
    if scope.hasParts then withParts styles (lines.flatten.flatMap (·.letters)) label else return label

end Svg

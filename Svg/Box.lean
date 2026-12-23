import Svg.Row

/-!
# Boxes

Lays out what labels in HTML are made of, as a browser does: words in lines, and boxes below or beside each other. All lengths are
in the units of the drawing, with `y` downwards.
-/

namespace Svg

open Pdf (Rectangle Color)
open Xml (Element)

/-- Something for each side of a box. -/
structure Sides (α : Type) where
  top : α
  right : α
  bottom : α
  left : α
deriving Inhabited

namespace Sides

instance : EmptyCollection (Sides Float) := ⟨0, 0, 0, 0⟩

def map {α β : Type} (change : α → β) (sides : Sides α) : Sides β :=
  ⟨change sides.top, change sides.right, change sides.bottom, change sides.left⟩

def across (sides : Sides Float) : Float := sides.left + sides.right

def down (sides : Sides Float) : Float := sides.top + sides.bottom

end Sides

/-- How far something reaches above and below the line that letters stand on. -/
structure Reach where
  above : Float := 0
  below : Float := 0
deriving Inhabited

def Reach.union (one other : Reach) : Reach := { above := max one.above other.above, below := max one.below other.below }

def Reach.lifted (reach : Reach) (rise : Float) : Reach := { above := reach.above + rise, below := reach.below - rise }

/-- Where a box stands in a line of text. -/
inductive Standing where
  /-- Its last line is so far above the one around it. -/
  | line (rise : Float)
  /-- Its middle is so far above the line. -/
  | middle (rise : Float)
  | top
  | bottom
deriving Inhabited

/-- What an element asks for the box around it. A percentage is a part of the room that there is. -/
structure Frame where
  margin : Sides Float := {}
  border : Sides Float := {}
  padding : Sides Float := {}
  /-- The colours of its border. -/
  colors : Sides Color := default
  background? : Option Color := none
  width? : Option Length := none
  leastWidth? : Option Length := none
  mostWidth? : Option Length := none
  height? : Option Length := none
  leastHeight? : Option Length := none
  mostHeight? : Option Length := none
  /-- Whether these sizes have its border and its padding in them. -/
  isBorderBox : Bool := false
  /-- Whether it is only as wide as what is in it. -/
  isShrunk : Bool := false
  /-- Whether the margins inside of it never touch those outside. -/
  isClosed : Bool := false
  /-- Whether nothing is seen outside of it. -/
  isCut : Bool := false
  /-- The part of the free room beside it that is on its left. -/
  shift : Float := 0
  /-- The part of the free room in the cell of a table that is above its content. -/
  above : Float := 0
  /-- How many columns of a table it takes. -/
  columns : Nat := 1
  /-- The sign in front of an item of a list, and where it starts. -/
  mark? : Option (Array Letter × Float) := none
deriving Inhabited

mutual

inductive Box where
  | mk (frame : Frame) (content : Content)

inductive Content where
  | blocks (blocks : Array Block)
  /-- Boxes beside each other, and the parts of the free room that are before them, across and down. -/
  | row (boxes : Array Box) (across down : Float)
  /-- The rows of a table, and how far its cells are apart. -/
  | table (rows : Array (Array Box)) (gap : Float)
  /-- A picture of a size. -/
  | picture (element : Element) (width height : Float)

/-- What is below something else. -/
inductive Block where
  | box (box : Box)
  /-- Lines of words, which reach at least as far as `strut`. -/
  | lines (words : Array Word) (strut : Reach) (anchor : Anchor)

/-- What stays together in a line. -/
structure Word where
  /-- Its letters with the space after them, if it isn't a box. -/
  letters : Array Letter := #[]
  box? : Option (Box × Standing) := none
  /-- How wide it is without that space, and the space. -/
  width : Float := 0
  space : Float := 0
  reach : Reach := {}
  /-- The width of each letter, if the word can be parted when it is too long for a line. -/
  parts : Array Float := #[]
  /-- Whether no line can start with it. -/
  isTied : Bool := false
  endsLine : Bool := false

end

instance : Inhabited Box := ⟨.mk {} (.blocks #[])⟩
instance : Inhabited Word := ⟨{}⟩

/-! ## What comes of them -/

/-- Something to be seen. -/
inductive Shown where
  | area (width height : Float) (color : Color)
  /-- A part of a line. With `between?` and `hold` it is as in a `Row`. -/
  | letters (letters : Array Letter) (width : Float) (anchor : Anchor) (between? : Option String) (hold : Float)
  | picture (element : Element) (width height : Float)

/-- Something at its place. Letters stand there, and everything else has its upper left corner there. -/
structure Piece where
  x : Float
  y : Float
  shown : Shown
  /-- What it can be seen in. -/
  window? : Option Rectangle := none

private def Piece.moved (x y : Float) (piece : Piece) : Piece :=
  { piece with
    x := piece.x + x, y := piece.y + y
    window? := piece.window?.map fun { left, low, right, high } =>
      { left := left + x, low := low + y, right := right + x, high := high + y } }

/-- Something that has been laid out. -/
structure Laid where
  /-- Its size without its margins. -/
  width : Float := 0
  height : Float := 0
  margin : Sides Float := {}
  /-- How far down the letters of its first and its last line stand. -/
  lines? : Option (Float × Float) := none
  pieces : Array Piece := #[]
deriving Inhabited

namespace Laid

private def fullWidth (laid : Laid) : Float := laid.width + laid.margin.across

private def fullHeight (laid : Laid) : Float := laid.height + laid.margin.down

/-- Adds something at a place. -/
private def adding (all part : Laid) (x y : Float) : Laid :=
  let lines? := part.lines?.map fun (first, last) => (y + first, y + last)
  { all with
    lines? := match all.lines?, lines? with
      | some (first, _), some (_, last) => some (first, last)
      | known?, new? => known?.or new?
    pieces := all.pieces ++ part.pieces.map (·.moved x y) }

/-- Whether all letters are in a room. A pixel more doesn't matter. -/
def fits (laid : Laid) (width height : Float) : Bool :=
  laid.lines?.all (·.2 ≤ height) && laid.pieces.all fun { x, shown, .. } => match shown with
    | .letters _ across .. => x + across ≤ 1.01 * width + 1
    | _ => true

/-- Hides what is outside of a window. -/
def cut (laid : Laid) (window : Rectangle) : Laid :=
  { laid with pieces := laid.pieces.map fun piece =>
      { piece with window? := some (piece.window?.elim window window.intersect) } }

end Laid

/-- The margin that comes of two that touch each other. -/
private def merged (one other : Float) : Float := max 0 (max one other) + min 0 (min one other)

/-- Puts boxes below each other. The margins above and below them all are left to what is around them. -/
private def stacked (parts : Array Laid) : Laid :=
  let (all, gap) := parts.foldl (init := (({} : Laid), 0)) fun (all, gap) part =>
    let gap := merged gap part.margin.top
    if part.height == 0 && part.pieces.isEmpty then (all, merged gap part.margin.bottom)
    else
      let isFirst := all.height == 0 && all.pieces.isEmpty
      let y := if isFirst then 0 else all.height + gap
      ({ all.adding part part.margin.left y with
          width := max all.width part.fullWidth, height := y + part.height
          margin := if isFirst then { all.margin with top := gap } else all.margin }, part.margin.bottom)
  { all with margin := { all.margin with bottom := gap } }

private def sum (values : Array Float) : Float := values.foldl (· + ·) 0

/-- How wide boxes in a row get, given the least and the most that each of them needs. If there is no room for all, they get
smaller by the same part, except for those that would have less than they need. -/
private def shrunk (widths : Array (Float × Float)) (room : Float) : Array Float :=
  go widths.size (widths.map fun _ => false)
where
  go (count : Nat) (isLeast : Array Bool) : Array Float :=
    let (fixed, others) := (widths.zip isLeast).partition (·.2)
    let part := min 1 (max 0 (room - sum (fixed.map (·.1.1))) / max 1 (sum (others.map (·.1.2))))
    let next := (widths.zip isLeast).map fun ((least, most), isLeast) => isLeast || most * part < least
    match count with
    | count + 1 => if next == isLeast then result part isLeast else go count next
    | 0 => result part isLeast
  result (part : Float) (isLeast : Array Bool) : Array Float :=
    (widths.zip isLeast).map fun ((least, most), isLeast) => if isLeast then least else most * part

/-- How wide the columns of a table get, given the least and the most that each of them needs. -/
private def shares (widths : Array (Float × Float)) (room : Float) : Array Float :=
  let least := sum (widths.map (·.1))
  let most := sum (widths.map (·.2))
  let part := if most ≤ room then 1 else if room ≤ least then 0 else (room - least) / (most - least)
  widths.map fun (least, most) => least + part * (most - least)

/-! ## Frames -/

namespace Frame

variable (frame : Frame)

/-- How wide its border and its padding are together. -/
private def edges : Sides Float :=
  let { border, padding, .. } := frame
  ⟨border.top + padding.top, border.right + padding.right, border.bottom + padding.bottom, border.left + padding.left⟩

/-- Changes a size of its content to what the sizes in it say. Percentages say nothing as long as nobody knows of what. -/
private def limited (value : Float) (room? : Option Float) (edges : Float) (own? least? most? : Option Length) : Float :=
  let size? (length? : Option Length) : Option Float := do
    let length ← length?
    guard (length.unit != "%" || room?.isSome)
    return max 0 (length.units 0 (room?.getD 0) - if frame.isBorderBox then edges else 0)
  let value := (size? own?).getD value
  let value := (size? most?).elim value (min value)
  (size? least?).elim value (max value)

private def widthFor (width : Float) (room? : Option Float) : Float :=
  frame.limited width room? frame.edges.across frame.width? frame.leastWidth? frame.mostWidth?

private def heightFor (height : Float) (room? : Option Float) : Float :=
  frame.limited height room? frame.edges.down frame.height? frame.leastHeight? frame.mostHeight?

/-- The height of its content if that doesn't follow from what is in it. -/
private def ownHeight? (room? : Option Float) : Option Float := do
  let height ← frame.height?
  guard (height.unit != "%" || room?.isSome)
  return frame.heightFor 0 room?

/-- The sign in front of an item of a list, which is on its first line. -/
private def mark (content : Laid) : Array Piece :=
  match frame.mark?, content.lines? with
  | some (letters, x), some (y, _) => #[{ x, y, shown := .letters letters 0 .start none 0.5 }]
  | _, _ => #[]

/-- Its border and its background, given its size. -/
private def areas (width height : Float) : Array Piece :=
  let { border, colors, background?, .. } := frame
  let area (x y width height : Float) (color : Color) : Array Piece :=
    if color.alpha > 0 && width > 0 && height > 0 then #[{ x, y, shown := .area width height color }] else #[]
  background?.elim #[] (area 0 0 width height) ++ area 0 0 width border.top colors.top
    ++ area (width - border.right) 0 border.right height colors.right
    ++ area 0 (height - border.bottom) width border.bottom colors.bottom ++ area 0 0 border.left height colors.left

/-- Puts it around its content. `room?` is the height that percentages are of. The cell of a table is as high as its row. -/
private def around (content : Laid) (width : Float) (room? : Option Float) (height? : Option Float := none) : Laid :=
  let { margin, border, .. } := frame
  let edges := frame.edges
  /- Without anything between them, a margin inside of a box touches the one outside. -/
  let isOpenAbove := !frame.isClosed && edges.top == 0
  let isOpenBelow := !frame.isClosed && edges.bottom == 0 && (frame.ownHeight? room?).isNone
  let before := if isOpenAbove then 0 else content.margin.top
  let own := before + content.height + if isOpenBelow then 0 else content.margin.bottom
  let height := height?.elim (frame.heightFor own room?) (· - edges.down)
  let free := if height?.isSome then max 0 (height - own) else 0
  let (outerWidth, outerHeight) := (width + edges.across, height + edges.down)
  let content := { content with pieces := frame.mark content ++ content.pieces }
  let laid := ({ pieces := frame.areas outerWidth outerHeight } : Laid).adding content edges.left
    (edges.top + before + frame.above * free)
  let laid := { laid with
    width := outerWidth, height := outerHeight
    margin := { margin with
      top := if isOpenAbove then merged margin.top content.margin.top else margin.top
      bottom := if isOpenBelow then merged margin.bottom content.margin.bottom else margin.bottom } }
  if !frame.isCut then laid else laid.cut {
    left := border.left, low := border.top, right := outerWidth - border.right, high := outerHeight - border.bottom }

end Frame

/-- A cell of a table. How high it gets depends on the others in its row. -/
private structure Cell where
  frame : Frame
  content : Laid
  x : Float
  width : Float

private def Cell.laid (cell : Cell) (height? : Option Float := none) : Laid :=
  cell.frame.around cell.content cell.width none height?

/-! ## Lines -/

/-- Parts a word that is too long for any line. -/
private def Word.parted (word : Word) (room : Float) : Array Word :=
  if word.width ≤ room || word.parts.isEmpty then #[word]
  else
    let pieces := (word.letters.zip word.parts).foldl (init := #[]) fun (pieces : Array Word) (letter, width) =>
      match pieces.back? with
      | some last =>
        if last.width + width > room then pieces.push { word with letters := #[letter], width, isTied := false }
        else pieces.pop.push { last with letters := last.letters.push letter, width := last.width + width }
      | none => #[{ word with letters := #[letter], width }]
    let pieces := pieces.map ({ · with space := 0, endsLine := false, parts := #[] })
    let after := word.letters.extract word.parts.size word.letters.size
    pieces.modify (pieces.size - 1) fun last =>
      { last with letters := last.letters ++ after, space := word.space, endsLine := word.endsLine }

/-- Fills lines with words, each up to where there is no room left. -/
private def filled (words : Array (Word × Laid)) (room : Float) : Array (Array (Word × Laid)) :=
  (words.foldl (init := (#[], 0, false)) fun ((lines, used, isOpen) : Array (Array (Word × Laid)) × Float × Bool) (word, laid) =>
    let fits := isOpen && (word.isTied || used + word.width ≤ room + 0.01)
    let lines := if fits then lines.modify (lines.size - 1) (·.push (word, laid)) else lines.push #[(word, laid)]
    (lines, (if fits then used else 0) + word.width + word.space, !word.endsLine)).1

/-- Makes one word of those next to each other, so that they are set together. -/
private def glued (words : Array (Word × Laid)) : Array (Word × Laid) :=
  words.foldl (init := #[]) fun words (word, laid) =>
    match words.back? with
    | some (last, before) =>
      if last.box?.isSome || word.box?.isSome then words.push (word, laid)
      else words.pop.push ({ word with
        letters := last.letters ++ word.letters, width := last.width + last.space + word.width
        reach := last.reach.union word.reach }, before)
    | none => #[(word, laid)]

/-- How far a box is above the line that letters stand on, unless it keeps to the top or the bottom. -/
private def Standing.above? (laid : Laid) : Standing → Option Float
  | .line rise => some (rise + laid.margin.top + (laid.lines?.map (·.2)).getD (laid.height + laid.margin.bottom))
  | .middle rise => some (rise + laid.fullHeight / 2)
  | .top | .bottom => none

private def isSpace (letter : Letter) : Bool := letter.char == ' ' || letter.char == '\n'

/-- Puts the words of a line at their places. -/
private def lineOf (words : Array (Word × Laid)) (between? : Option String) (strut : Reach) (anchor : Anchor) (room : Float) :
    Laid :=
  let reach := words.foldl (init := strut) fun reach (word, laid) =>
    match word.box? with
    | some (_, standing) => (standing.above? laid).elim reach fun above =>
      reach.union { above, below := laid.fullHeight - above }
    | none => reach.union word.reach
  let reach := words.foldl (init := reach) fun reach (word, laid) =>
    let lack := max 0 (laid.fullHeight - reach.above - reach.below)
    match word.box? with
    | some (_, .top) => { reach with below := reach.below + lack }
    | some (_, .bottom) => { reach with above := reach.above + lack }
    | _ => reach
  let height := reach.above + reach.below
  let width := sum (words.map fun (word, _) => word.width + word.space) - (words.back?.map (·.1.space)).getD 0
  let start := match anchor with | .start => 0 | .middle => max 0 ((room - width) / 2) | .end_ => max 0 (room - width)
  let words := glued words
  let (laid, _) := words.foldl (init := (({} : Laid), start)) fun (line, x) (word, laid) =>
    let next := x + word.width + word.space
    match word.box? with
    | some (_, standing) =>
      let y := match standing with
        | .top => 0
        | .bottom => height - laid.fullHeight
        | _ => reach.above - (standing.above? laid).getD 0
      (line.adding laid (x + laid.margin.left) (y + laid.margin.top), next)
    | none =>
      let letters := word.letters.popWhile isSpace
      let shown := .letters letters word.width (if words.size == 1 then anchor else .start) between? 0.5
      ({ line with pieces := line.pieces.push { x, y := reach.above, shown } }, next)
  { laid with width, height, lines? := some (reach.above, reach.above) }

/-! ## Layout -/

mutual

/-- The least that a box needs across, and the most that is of use to it, with its margins. -/
private partial def Box.widths : Box → Float × Float
  | .mk frame content =>
    let (least, most) := content.widths
    let full (width : Float) : Float := frame.widthFor width none + frame.edges.across + frame.margin.across
    (full least, full most)

private partial def Content.widths : Content → Float × Float
  | .blocks blocks => blocks.foldl (init := (0, 0)) fun (least, most) block =>
    let (own, wanted) := block.widths
    (max least own, max most wanted)
  | .row boxes .. => boxes.foldl (init := (0, 0)) fun (least, most) box =>
    let (own, wanted) := box.widths
    (least + own, most + wanted)
  | .table rows gap =>
    let columns := columnsOf rows
    let gaps := gap * (columns.size.toFloat - 1) + 2 * max 0 gap
    (gaps + sum (columns.map (·.1)), gaps + sum (columns.map (·.2)))
  | .picture _ width _ => (width, width)

private partial def Block.widths : Block → Float × Float
  | .box box => box.widths
  | .lines words .. =>
    let (least, most, _) := words.foldl (init := (0, 0, 0, 0)) fun (least, most, used, tied) word =>
      let (own, wanted) := word.box?.elim (word.width, word.width) (·.1.widths)
      let tied := if word.isTied then tied + own else own
      (max least tied, max most (used + wanted), if word.endsLine then 0 else used + wanted + word.space, tied + word.space)
    (least, most)

/-- The least and the most that each column of a table needs. Cells that take several of them do not count. -/
private partial def columnsOf (rows : Array (Array Box)) : Array (Float × Float) :=
  rows.foldl (init := #[]) fun columns row =>
    (row.foldl (init := (columns, 0)) fun (columns, index) box =>
      let .mk { columns := span, .. } _ := box
      let columns := columns ++ .replicate (index + span - columns.size) (0, 0)
      let (own, wanted) := if span == 1 then box.widths else (0, 0)
      (columns.modify index fun (least, most) => (max least own, max most wanted), index + span)).1

end

mutual

/-- Lays out a box in a room that is so wide, and so high if that is known. -/
partial def Box.laid (box : Box) (room : Float) (height? : Option Float := none) : Laid :=
  let .mk frame content := box
  let free := max 0 (room - frame.margin.across - frame.edges.across)
  let width := if !frame.isShrunk then free else
    let (least, most) := content.widths
    max least (min most free)
  let width := frame.widthFor width (some room)
  let laid := frame.around (content.laid width (frame.ownHeight? height?)) width height?
  { laid with margin.left := laid.margin.left + frame.shift * max 0 (room - laid.fullWidth) }

private partial def Content.laid (content : Content) (width : Float) (height? : Option Float) : Laid :=
  match content with
  | .blocks blocks => stacked (blocks.map (·.laid width height?))
  | .row boxes across down =>
    let widths := shrunk (boxes.map (·.widths)) width
    let parts := (boxes.zip widths).map fun (box, width) => box.laid width height?
    let height := height?.getD (parts.foldl (fun height part => max height part.fullHeight) 0)
    let (laid, _) := parts.foldl (init := (({} : Laid), across * (width - sum widths))) fun (laid, x) part =>
      (laid.adding part (x + part.margin.left) (down * (height - part.fullHeight) + part.margin.top), x + part.fullWidth)
    let held (piece : Piece) : Piece := match piece.shown with
      | .letters letters width anchor between? _ => { piece with shown := .letters letters width anchor between? down }
      | _ => piece
    { laid with width, height, pieces := laid.pieces.map held }
  | .table rows gap =>
    let columns := columnsOf rows
    let edge := max 0 gap
    let room := width - gap * (columns.size.toFloat - 1) - 2 * edge
    let widths := shares columns room
    /- All of the width that the table has been given goes to its columns. -/
    let most := sum widths
    let widths := if 0 < most && most < room then widths.map (· * room / most) else widths
    let rows := rows.map fun row =>
      (row.foldl (init := (#[], edge, 0)) fun ((cells, x, index) : Array Cell × Float × Nat) (.mk frame content) =>
        let last := index + frame.columns
        let full := sum (widths.extract index last) + gap * (frame.columns.toFloat - 1)
        let width := max 0 (full - frame.edges.across)
        (cells.push { frame, content := content.laid width none, x, width }, x + full + gap, last)).1
    let heights := rows.map (·.foldl (fun height cell => max height cell.laid.height) 0)
    /- Rows share all of the height, too. -/
    let own := sum heights
    let free := max 0 (height?.getD 0 - own - gap * (rows.size.toFloat - 1) - 2 * edge)
    let laid := (rows.zip heights).foldl (init := ({ height := edge } : Laid)) fun table (cells, height) =>
      let height := height + free * if own > 0 then height / own else 1 / rows.size.toFloat
      let table := cells.foldl (fun table cell => table.adding (cell.laid height) cell.x table.height) table
      { table with height := table.height + height + gap }
    { laid with width, height := laid.height - gap + edge }
  | .picture element width height => { width, height, pieces := #[{ x := 0, y := 0, shown := .picture element width height }] }

private partial def Block.laid (block : Block) (room : Float) (height? : Option Float) : Laid :=
  match block with
  | .box box => box.laid room height?
  | .lines words strut anchor =>
    let words := (words.flatMap (·.parted room)).map fun word =>
      let laid := word.box?.elim {} (·.1.laid room height?)
      (if word.box?.isSome then { word with width := laid.fullWidth } else word, laid)
    let lines := filled words room
    stacked <| lines.mapIdx fun index line =>
      let before? := (lines[index - 1]?.bind (·.back?)).filter fun (word, _) => index > 0 && !word.endsLine
      let between? := before?.map fun (word, _) => if word.letters.back?.any isSpace then " " else ""
      lineOf line between? strut anchor room

end

/-- Lays out what is in an element of a size. If it isn't as high, `above` is the part of the free room that is over it. -/
def layBlocks (blocks : Array Block) (width height above : Float) : Laid :=
  ({ isClosed := true, above } : Frame).around ((Content.blocks blocks).laid width (some height)) width none (some height)

end Svg

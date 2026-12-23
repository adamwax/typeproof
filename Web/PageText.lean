import Std.Data.HashSet
import Pdf.Geometry
import Pdf.ShowText
import Web.Letters
import Web.Reading

/-! The text of a PDF page. A PDF only says where its words stand. Here they become lines and paragraphs, so that they can
be selected, copied and searched. -/

namespace Web

open Pdf (Matrix TextSpan)

/-- Text at one height of a line, all of which is read in the same direction. -/
structure TextPiece where
  text : String
  /-- Where along the line each character starts, and then where the last one ends. These go down in text that is read from
  the right. -/
  edges : Array Float
  /-- The number that the glyph of each character has on the page. -/
  numbers : Array Nat
  /-- How far above the origin of the line it stands. -/
  rise : Float
  size : Float
  /-- How many characters of the page come before it. -/
  start : Nat := 0
deriving Inhabited

namespace TextPiece

def length (piece : TextPiece) : Nat := piece.edges.size - 1

def stop (piece : TextPiece) : Nat := piece.start + piece.length

def left (piece : TextPiece) : Float := min (piece.edges.getD 0 0) (piece.edges.getD piece.length 0)

def right (piece : TextPiece) : Float := max (piece.edges.getD 0 0) (piece.edges.getD piece.length 0)

def isFromRight (piece : TextPiece) : Bool := piece.edges.getD piece.length 0 < piece.edges.getD 0 0

def widths (piece : TextPiece) : Array Float :=
  (Array.range piece.length).map fun index => (piece.edges.getD (index + 1) 0 - piece.edges.getD index 0).abs

/-- Where it ends, apart from a space at the end. -/
def inkRight (piece : TextPiece) : Float :=
  if piece.text.endsWith " " then piece.edges.getD (piece.length - 1) 0 else piece.right

def low (piece : TextPiece) : Float := piece.rise - 0.25 * piece.size

def high (piece : TextPiece) : Float := piece.rise + 0.8 * piece.size

def move (piece : TextPiece) (dx dy : Float) : TextPiece :=
  { piece with edges := piece.edges.map (· + dx), rise := piece.rise + dy }

/-- The piece without its last character. -/
def dropLast (piece : TextPiece) : TextPiece :=
  { piece with text := (piece.text.dropEnd 1).copy, edges := piece.edges.pop, numbers := piece.numbers.pop }

/-- Some of its characters, which stand from left to right in it, as one reads them. Brackets that are as they look on the page
change where that is from the right. -/
def read (piece : TextPiece) (start stop : Nat) (isFromRight areShown : Bool) : TextPiece :=
  let letters := (piece.text.toList.drop start).take (stop - start)
  let (edges, numbers) := (piece.edges.extract start (stop + 1), piece.numbers.extract start stop)
  if isFromRight then
    let letters := if areShown then letters.map Reading.turned else letters
    { piece with text := .ofList letters.reverse, edges := edges.reverse, numbers := numbers.reverse }
  else { piece with text := .ofList letters, edges, numbers }

end TextPiece

/-- Text along a baseline, with what stands a little above or below it. -/
structure TextLine where
  /-- Maps the space of the line onto the page. There x goes along the line and y upwards, both in points. -/
  place : Matrix
  /-- From left to right, until it is known how one reads them. -/
  pieces : Array TextPiece
  /-- Whether one reads the paragraph from the right that it belongs to. -/
  isFromRight : Bool := false
  /-- The height of the baseline, which is where the largest text stands. -/
  rise : Float
  size : Float
  /-- Where the text on the baseline ends. -/
  reached : Float
  left : Float
  /-- Where all of it ends, apart from a space at the end. -/
  right : Float
  /-- Whether it ends with an accent or a stroke for the letter that comes next. -/
  awaitsLetter : Bool
  low : Float
  high : Float
deriving Inhabited

namespace TextLine

/-- Whether a character means something. PDFs also have some that only fonts know, such as the parts of a large brace. -/
def isReadable (c : Char) : Bool :=
  let code := c.toNat
  code ≥ 0x20 && !(0xe000 ≤ code && code < 0xf900) && !(0x200b ≤ code && code < 0x2010) && code != 0xfeff && code != 0xfffd

/-- Whether TeX sets a letter under the mark before it, given where both start. -/
def isUnder (mark letter size : Float) : Bool := letter < mark + 0.2 * size

/-- Puts accents and strokes on the letters after them. -/
def composeWithin (piece : TextPiece) : TextPiece :=
  let { text, edges, numbers, size, .. } := piece
  let rec go : List Char → Nat → TextPiece → TextPiece
    | mark :: letter :: rest, index, done =>
      let (start, next) := (edges.getD index 0, edges.getD (index + 1) 0)
      match if isUnder start next size then Letters.compose? mark letter else none with
      | some whole =>
        let isOne := whole.length == 1
        let number := numbers.getD (index + 1) 0
        go rest (index + 2) { done with
          text := done.text ++ whole
          edges := if isOne then done.edges.push start else (done.edges.push start).push (edges.getD (index + 2) 0)
          numbers := if isOne then done.numbers.push number else (done.numbers.push number).push number }
      | none => go (letter :: rest) (index + 1) { done with
          text := done.text.push mark, edges := done.edges.push start, numbers := done.numbers.push (numbers.getD index 0) }
    | last, index, done => { done with
        text := done.text ++ String.ofList last, edges := done.edges ++ edges.extract index edges.size
        numbers := done.numbers ++ numbers.extract index numbers.size }
  if text.any Letters.isMark then go text.toList 0 { piece with text := "", edges := #[], numbers := #[] } else piece

/-- The line that a span makes by itself. -/
def ofSpan? (span : TextSpan) : Option TextLine := do
  let { text, ends, numbers, place := { a, b, c, d, e, f }, .. } := span
  let stretch := (a * a + b * b).sqrt
  let area := a * d - b * c
  guard (stretch > 0 && area.abs > 0)
  let (x, y, size) := (a / stretch, b / stretch, area.abs / stretch)
  let (up, down) := if area < 0 then (y, -x) else (-y, x)
  let isNeeded (index : Nat) : Bool := index > 0 && ((text.toList.drop (index - 1)).head?.any (·.toNat ≥ 0x590))
  let letters := text.toList.zipIdx.filter fun (c, index) => isReadable c || Letters.isJoiner c && isNeeded index
  guard !letters.isEmpty
  let kept := (letters.map (·.2)).toArray
  let (text, ends, numbers) := if kept.size == ends.size then (text, ends, numbers)
    else (.ofList (letters.map (·.1)), kept.map (ends.getD · 0), kept.map (numbers.getD · 0))
  let text := text.replace "\u00AD" "-"
  let awaitsLetter := text.back?.any Letters.isMark
  let edges := ends.foldl (init := #[0]) fun edges stop => edges.push (stop * stretch)
  let piece := composeWithin { text, edges, numbers, rise := 0, size }
  return {
    place := { a := x, b := y, c := up, d := down, e, f }, pieces := #[piece], rise := 0, size, reached := piece.inkRight
    left := piece.left, right := piece.inkRight, low := piece.low, high := piece.high, awaitsLetter }

def isParallel (line other : TextLine) : Bool :=
  let (a, b) := (line.place, other.place)
  a.a * b.a + a.b * b.b > 0.9998 && a.c * b.c + a.d * b.d > 0.9998

/-- A point of the page in the space of the line. -/
def locate (line : TextLine) (x y : Float) : Float × Float :=
  let { a, b, c, d, e, f } := line.place
  ((x - e) * a + (y - f) * b, (x - e) * c + (y - f) * d)

/-- Where the origin of another line is in the space of this one. -/
def offset (line other : TextLine) : Float × Float := line.locate other.place.e other.place.f

/-- Another line in the space of this one, which it is parallel to. -/
def bring (line other : TextLine) : TextLine :=
  let (dx, dy) := line.offset other
  { other with
    place := line.place, pieces := other.pieces.map (·.move dx dy), rise := other.rise + dy, reached := other.reached + dx
    left := other.left + dx, right := other.right + dx, low := other.low + dy, high := other.high + dy }

/-- Whether text at the height `rise` is on the baseline of this line. -/
def isLevel (line : TextLine) (rise size : Float) : Bool :=
  (rise - line.rise).abs < 0.2 * max line.size size

/-- A gap this wide, in units of the size of the text, separates the cells of a table. -/
def cellGap : Float := 1.15

/-- Fills the gap before another line, which goes on from this one, with a space, or with a tab if it is wide. The two parts
of a fraction get a space between them, too, and the lower one can go on below the upper one. -/
def spaceBefore (line next : TextLine) : TextLine :=
  match line.pieces.back? with
  | none => line
  | some last =>
    let isSpaced := last.text.endsWith " "
    let goesOn := (last.rise - next.rise).abs < 0.2 * next.size
    let gap := (next.left - if goesOn then last.inkRight else line.right) / line.size
    let isBelow := next.left < line.right && (last.rise - next.rise).abs > next.size
    if gap < Pdf.Canvas.wordGap && !isSpaced && !isBelow then line
    else
      let { text, edges, numbers, .. } := if isSpaced then last.dropLast else last
      let space := if gap < cellGap then ' ' else '\t'
      { line with
        pieces := line.pieces.pop.push { last with
          text := text.push space, edges := edges.push (max last.inkRight next.left)
          numbers := numbers.push (last.numbers.back?.getD 0) } }

/-- Puts an accent at the end of a line on the letter under it, which the next line starts with. TeX sets one over the
other. -/
def compose (line next : TextLine) : TextLine × TextLine :=
  let composed := do
    guard line.awaitsLetter
    let last ← line.pieces.back?
    let first ← next.pieces[0]?
    let mark ← last.text.back?
    let letter ← first.text.front?
    let whole ← Letters.compose? mark letter
    let left := last.edges.getD (last.length - 1) 0
    guard (isUnder left first.left next.size)
    let (edges, numbers) := if whole.length == 1 then (first.edges, first.numbers)
      else (first.edges.insertIdx! 1 (first.edges.getD 1 0), first.numbers.insertIdx! 0 (first.numbers.getD 0 0))
    let next := { next with pieces := next.pieces.set! 0 { first with text := whole ++ first.text.drop 1, edges, numbers } }
    let pieces := if last.length == 1 then line.pieces.pop else line.pieces.pop.push last.dropLast
    let right := pieces.foldl (fun right (piece : TextPiece) => max right piece.inkRight) line.left
    return ({ line with pieces, right, reached := min line.reached right }, next)
  composed.getD (line, next)

/-- Whether another line only makes the end of this one bolder, by setting the same letters again almost in their place. -/
def isRepeatedBy (line other : TextLine) : Bool :=
  match line.pieces.back?, other.pieces with
  | some last, #[piece] =>
    let (dx, dy) := line.offset other
    let near := 0.15 * piece.size
    piece.length ≤ last.length && (piece.left + dx - last.edges.getD (last.length - piece.length) 0).abs < near &&
      (piece.rise + dy - last.rise).abs < near && last.text.endsWith piece.text && line.isParallel other
  | _, _ => false

/-- The words of a line, whose last one can have a hyphen at the end. -/
def text (line : TextLine) : String := line.pieces.foldl (fun text piece => text ++ piece.text) ""

/-- Whether it is the large letter that a paragraph starts with, and the other line, which is in its space, is the first one beside it.
Such a letter is as tall as two lines or more, and no letter is that much larger than what TeX sets as its exponent. -/
def isInitialOf (line next : TextLine) : Bool :=
  line.text.length ≤ 2 && line.size > 2.25 * next.size && next.rise - line.rise > 0.95 * next.size && (line.high - next.high).abs < next.size

/-- The large letter that it starts with, if there is one, maybe after a quotation mark. It hangs down from the line, beside the next ones. -/
def initial? (line : TextLine) : Option TextPiece := (line.pieces.extract 0 2).find? (·.size > 1.5 * line.size)

/-- The lower end of that letter. It is a capital, so nothing of it reaches into the line below. -/
def feet (line : TextLine) (letter : TextPiece) : Float := letter.rise - 0.25 * line.size

/-- Takes in another line, which goes on from this one. -/
def append (line next : TextLine) : TextLine :=
  let (line, next) := line.compose (line.bring next)
  if line.pieces.isEmpty then next
  else if line.isInitialOf next then
    -- Some room beside the letter is only there because it is so large.
    let isWord := next.left - line.right > 0.35 * next.size
    let { pieces, .. } := if isWord then { line with size := next.size }.spaceBefore next else line
    { next with pieces := pieces ++ next.pieces, left := min line.left next.left, right := max line.right next.right }
  else
    let { pieces, .. } := line.spaceBefore next
    let (rise, size, reached) :=
      if next.size > 1.1 * line.size then (next.rise, next.size, next.reached)
      else if line.isLevel next.rise next.size then (line.rise, line.size, next.reached)
      else (line.rise, line.size, line.reached)
    { line with
      pieces := pieces ++ next.pieces, rise, size, reached
      left := min line.left next.left, right := max line.right next.right
      low := min line.low next.low, high := max line.high next.high, awaitsLetter := next.awaitsLetter }

/-- Whether another line goes on from this one, on the baseline or as an exponent, an index or part of a fraction. -/
def leadsTo (line next : TextLine) : Bool :=
  let (dx, dy) := line.offset next
  let (left, rise) := (next.left + dx, next.rise + dy)
  let (gap, larger) := (left - line.right, max line.size next.size)
  if !line.isParallel next then false
  else if line.isLevel rise next.size then gap > (if line.awaitsLetter then -1.2 else -0.7) * larger
  else
    let top := min (rise + 0.75 * next.size) (line.rise + 0.75 * line.size)
    let bottom := max (rise - 0.25 * next.size) (line.rise - 0.25 * line.size)
    top - bottom > 0.3 * min line.size next.size && left > line.reached - 0.7 * larger && gap < 2 * larger

/-- Whether another line ends where this one starts. Some PDFs have Hebrew and Arabic in the order in which one reads it. -/
def leadsBack (line next : TextLine) : Bool :=
  let (dx, dy) := line.offset next
  let larger := max line.size next.size
  let gap := line.left - (next.right + dx)
  let isFromRight (line : TextLine) : Bool := line.pieces.any (·.text.toList.any Pdf.Spelling.isFromRight)
  line.isParallel next && line.isLevel (next.rise + dy) next.size && next.left + dx < line.left - 0.05 * larger &&
    -0.3 * larger < gap && gap < cellGap * larger && (isFromRight line || isFromRight next)

/-- Whether another line goes on from this one after `between`, which is above and below a large operator. -/
def leadsOver (line : TextLine) (between : Array TextLine) (next : TextLine) : Bool :=
  let near := 0.7 * line.size
  line.isParallel next &&
    let next := line.bring next
    line.isLevel next.rise next.size && next.left - line.right < 8 * line.size && between.all fun other =>
      line.isParallel other &&
        let other := line.bring other
        other.left > line.right - near && other.right < next.left + near && (other.rise - line.rise).abs < 4 * line.size

/-- Where one starts to read the line, and where one ends. Both are larger the later one gets there. -/
def start (line : TextLine) : Float := if line.isFromRight then -line.right else line.left
def stop (line : TextLine) : Float := if line.isFromRight then -line.left else line.right

/-- How wide the first word is. -/
def firstWord (line : TextLine) : Float :=
  let space? := line.pieces.findSome? fun piece => (piece.text.toList.findIdx? (·.isWhitespace)).bind (piece.edges[·]?)
  (space?.map fun space => if line.isFromRight then -space else space).getD line.stop - line.start

/-- Whether it is a row of a table. -/
def isRow (line : TextLine) : Bool := line.pieces.any (·.text.contains '\t')

/-- Whether its gaps are wide only because the line had to be as long as this neighbour. -/
def isStretched (line neighbour : TextLine) : Bool :=
  let size := line.size
  let isNarrow (piece : TextPiece) : Bool := (piece.text.toList.zip piece.widths.toList).all fun (c, width) =>
    c != '\t' || width < 2.5 * size
  !neighbour.isRow && (line.right - neighbour.right).abs < 0.1 * size && (line.left - neighbour.left).abs < 2.5 * size &&
    line.pieces.all isNarrow

/-- Whether all characters are equally wide, as they are in program code. -/
def isMonospaced (line : TextLine) : Bool :=
  let widths := line.pieces.flatMap (·.widths)
  let width := widths.getD 0 0
  widths.size > 2 && widths.all fun other => (other - width).abs < 0.02 * line.size

def startsWithBullet (line : TextLine) : Bool := line.text.front?.any ("•◦▪‣▶■".contains ·)

/-- Whether it could start an entry of a list, with a dash or with a label such as `(a)`, `2.` or `[17]`. -/
def startsWithLabel (line : TextLine) : Bool :=
  let word := (line.text.takeWhile (!·.isWhitespace)).copy
  let isLabel := [")", ".", "]"].any fun mark => word.endsWith mark
  let label := word.toList.filter fun c => !"()[].".contains c
  ["–", "∗", "·", "-", "*"].contains word ||
    (isLabel && !label.isEmpty && (label.all (·.isDigit) || label.length == 1 || label.all ("ivx".contains ·)))

/-- Puts its characters into the order in which one reads them. What matters for that is the direction of the line, which can be
another than that of its paragraph. -/
def read (line : TextLine) (isFromRight areShown : Bool) : TextLine :=
  let (_, parts) := line.pieces.foldl (init := (0, #[])) fun (offset, parts) piece => (offset + piece.length, parts.push (offset, piece))
  let runs := Reading.order (line.text.toList.toArray) isFromRight areShown
  let pieces := runs.flatMap fun { start, stop, isRightToLeft } =>
    let own := parts.filterMap fun (offset, piece) =>
      if start < offset + piece.length && offset < stop then some (piece.read (start - offset) (stop - offset) isRightToLeft areShown) else none
    if isRightToLeft then own.reverse else own
  { line with pieces }

end TextLine

/-- Lines below each other, as in a paragraph. All of them are in one space, in which this says what they cover. -/
structure TextBlock where
  /-- The index of its first line, and of the one after its last. -/
  first : Nat
  stop : Nat
  left : Float
  right : Float
  low : Float
  high : Float
deriving Inhabited

structure PageText where
  /-- Everything that can be selected, one paragraph per line. -/
  text : String := ""
  /-- How many characters that is. -/
  length : Nat := 0
  lines : Array TextLine := #[]
  blocks : Array TextBlock := #[]
deriving Inhabited

namespace PageText

/-- Ends a line after a hyphen or a dash, when the next word follows without a space. -/
def wordBreak : Char := '\u200B'

/-- Joins the last two lines if the later one ends where the other starts. -/
def joinBack (lines : Array TextLine) : Array TextLine :=
  match lines[lines.size - 2]?, lines.back? with
  | some line, some next => if lines.size ≥ 2 && line.leadsBack next then lines.pop.pop.push (next.append line) else lines
  | _, _ => lines

/-- Adds a line, or lets the last ones go on with it. -/
def addLine (lines : Array TextLine) (next : TextLine) : Array TextLine :=
  if lines.back?.any (·.isRepeatedBy next) then lines
  else if lines.back?.any (·.leadsBack next) then joinBack (joinBack (lines.push next))
  else joinBack <|
  let after (back : Nat) : Array TextLine := lines.extract (lines.size - back) lines.size
  let isStart (back : Nat) : Bool :=
    back < lines.size && match lines[lines.size - 1 - back]? with
    | some line => if back == 0 then line.leadsTo next else line.leadsOver (after back) next
    | none => false
  match (List.range 6).find? isStart with
  | none => lines.push next
  | some back =>
    let joined := (after back).foldl TextLine.append (lines.getD (lines.size - 1 - back) default)
    (lines.extract 0 (lines.size - 1 - back)).push (joined.append next)

/-- Groups lines that follow each other downwards, and brings those of each block into one space. -/
def blocksOf (lines : Array TextLine) : Array TextLine × Array TextBlock :=
  lines.foldl (init := (#[], #[])) fun (lines, blocks) next =>
    let index := lines.size
    let alone := (lines.push next, blocks.push { next with first := index, stop := index + 1 })
    match lines.back?, blocks.back? with
    | some last, some block =>
      let line := last.bring next
      let drop := last.rise - line.rise
      let isBelow := 0 < drop && drop < 3 * max last.size line.size && line.left < block.right && block.left < line.right
      if last.isParallel next && isBelow then
        (lines.push line, blocks.pop.push { block with
          stop := index + 1, left := min block.left line.left, right := max block.right line.right
          low := min block.low line.low, high := max block.high line.high })
      else alone
    | _, _ => alone

/-! ### Paragraphs -/

def isLetter (c : Char) : Bool := c.isAlpha || (c.toNat ≥ 0xc0 && c.toNat < 0x2000)

/-- Whether a letter is from one of the scripts without capitals, such as Hebrew, Hindi and Chinese. -/
def isCaseless (c : Char) : Bool :=
  let code := c.toNat
  (0x590 ≤ code && code < 0x1e00) || (0x2e80 ≤ code && code < 0x1d000) || 0x20000 ≤ code

def isSmallLetter (c : Char) : Bool := c.isLower || (c.toNat ≥ 0xdf && c.toNat < 0x2000 && !isCaseless c && Letters.small c == c)

/-- How far a line is below the one before, in units of the size of the text. -/
def drop (line next : TextLine) : Float := (line.rise - next.rise) / line.size

/-- Whether a line ends with a sentence. -/
def isFinished (line : TextLine) : Bool := line.text.back?.any (".:?!”)؟۔。？！".contains ·)

/-- Whether a line starts in the middle of a sentence, as far as its first letter tells. -/
def isWithin (line : TextLine) (before : TextLine) : Bool :=
  line.text.front?.any fun c => isSmallLetter c || (isCaseless c && !isFinished before)

/-- How far apart the lines of a block are where they are closest, apart from parts of formulas. In scripts without capitals it is how far
they mostly are within a sentence. The letters of some Arabic fonts are so tall that TeX moves lines apart. -/
def leading (lines : Array TextLine) : Float :=
  let pairs := (lines.zip (lines.extract 1 lines.size)).map fun (line, next) => (line, next, drop line next)
  let least := pairs.foldl (init := 3) fun least (_, _, drop) => if drop < 0.95 then least else min least drop
  let stop := lines.foldl (init := -(1 / 0)) fun stop line => max stop line.stop
  let within := pairs.filterMap fun (line, next, drop) =>
    let isWithin := next.text.front?.any isCaseless && !isFinished line && line.stop + 0.1 * line.size > stop
    if isWithin && drop < 2 * least then some drop else none
  max least ((within.qsort (· < ·)).getD (within.size / 2) least)

/-- Whether two lines end at the same place, as those of a justified paragraph do. -/
def endAlike (line other : TextLine) : Bool := (line.stop - other.stop).abs < 0.01 * line.size

/-- Where most lines start if only the first line of each paragraph sticks out, as in many lists of references. There, each line that
sticks out goes on below, or is a paragraph by itself and seldom full. In other text, lines further out follow each other. -/
def hangsAt? (lines : Array TextLine) : Option Float := do
  let stop := lines.foldl (fun stop line => max stop line.stop) (-(1 / 0))
  let pairs := (lines.zip (lines.extract 1 lines.size)).filter fun (line, next) => !line.isRow && !next.isRow
  let isFull (line : TextLine) : Bool := line.stop > stop - 1.5 * line.size
  let inner := (pairs.filter fun (line, next) => isFull line && line.start + 0.3 * line.size < next.start).map (·.2.start)
  let near (place : Float) : Nat := (inner.filter fun other => (other - place).abs < 0.5).size
  let place ← inner.foldl (fun best place => if best.all (near · < near place) then some place else best) none
  let sticksOut (line : TextLine) : Bool := line.start < place - 0.3 * line.size
  let (signs, others) := pairs.foldl (init := (0, 0)) fun (signs, others) (line, next) =>
    if !sticksOut line then (signs, others)
    else if sticksOut next then (signs, if isFull line || endAlike line next then others + 1 else others)
    else if isFull line then (signs + 1, others)
    else (signs, others + 1)
  guard (signs ≥ 2 && signs > others)
  return place

/-- Whether a paragraph ends with the line at `index`, although others of its block follow. In a block whose lines start at
`hangsAt`, lines that stick out start one. -/
def endsParagraph (lines : Array TextLine) (leading : Float) (hangsAt : Option Float) (index : Nat) : Bool :=
  let line := lines.getD index default
  let next := lines.getD (index + 1) default
  let before := if index = 0 then none else lines[index - 1]?
  let size := line.size
  let drop := drop line next
  let isSmall := next.text.front?.any isSmallLetter
  let isApart := drop > (if isSmall then 2 else 1.3) * leading
  if line.isRow || next.isRow || line.isMonospaced || next.isMonospaced then true
  else if line.text.endsWith "-" then false
  else if (next.size - size).abs > 0.1 * size || next.startsWithBullet then true
  else
    let sticksOut (line : TextLine) : Bool := hangsAt.any (line.start < · - 0.3 * line.size)
    let isJustified := sticksOut line && sticksOut next && (endAlike line next || before.any fun before => sticksOut before && endAlike before line)
    if hangsAt.isSome && !isJustified then isApart || sticksOut next
    else
      -- TeX would have put the next word on this line if there were room for it.
      let margin := ((before.toArray.push next).filter (!·.isRow)).foldl (fun margin other => max margin other.stop) line.stop
      let isFinished := isFinished line
      let isLevelWith (other : TextLine) : Bool := (other.start - line.start).abs < 0.5 * size
      let isIndented := next.start > line.start + 0.5 * size && before.all isLevelWith
      let isOutdented := next.start < line.start - 0.5 * size && before.any isLevelWith
      if line.stop + 0.3 * size + next.firstWord < margin then true
      else if next.startsWithLabel && (isFinished || next.start < line.start - 0.5 * size || line.startsWithLabel && isLevelWith next) then true
      else isApart || (!isSmall && isFinished && (isIndented || isOutdented))

/-- How much speaks for reading lines from the right, and against it. Hebrew and Arabic words are shorter, and have foreign words between them
more often than the other way around. -/
def lean : Nat × Nat × Int → Int
  | (right, left, stops) => 3 * right / 2 - left + 16 * stops

/-- Whether a line is read from the right. One with a single kind of letters goes by these and by its stops. The others also go by their paragraph,
and by what else is around them. -/
def isLineFromRight (line : Nat × Nat × Int) (isFromRight : Bool) (around : Int) : Bool :=
  let (right, left, stops) := line
  let leaning := 2 * lean line + around
  if right == 0 && left == 0 then isFromRight
  else if right == 0 || left == 0 then if stops == 0 then right > 0 else stops > 0
  else if 2 * leaning.natAbs < right + left then isFromRight
  else leaning > 0

/-- Puts what is on each line into the order in which one reads it. -/
def readLines (lines : Array TextLine) (blocks : Array TextBlock) : Array TextLine :=
  if !lines.any (·.pieces.any (·.text.toList.any Pdf.Spelling.isFromRight)) then lines
  else
    let rows := lines.map fun line => Reading.Row.of line.text.toList.toArray
    let (own, others) := (rows.map (·.shownBrackets)).foldl (init := (0, 0)) fun (own, others) next => (own + next.1, others + next.2)
    let areShown := if own == 0 then others ≥ 0 else own > 0
    let evidence := rows.map (·.evidence)
    let sum (first stop : Nat) : Nat × Nat × Int := (evidence.extract first stop).foldl (init := (0, 0, 0)) fun (right, left, stops) other =>
      (right + other.1, left + other.2.1, stops + other.2.2)
    let page := lean (sum 0 lines.size)
    blocks.foldl (init := lines) fun lines { first, stop, .. } =>
      let own := sum first stop
      let isFromRight := if 3 * (lean own).natAbs < own.1 + own.2.1 then page > 0 else lean own > 0
      let around := lean own / (stop - first) + page / lines.size
      (List.range' first (stop - first)).foldl (init := lines) fun lines index =>
        let isLineFromRight := isLineFromRight (evidence.getD index default) isFromRight around
        lines.modify index fun line => { line.read isLineFromRight areShown with isFromRight }

/-- Puts lines together to the text of a page. -/
def ofLines (lines : Array TextLine) : PageText := Id.run do
  let (lines, blocks) := blocksOf lines
  let lines := readLines lines blocks
  let mut set := #[]
  let mut text := ""
  let mut length := 0
  for block in blocks do
    let own := lines.extract block.first block.stop
    let letters := own.filterMap TextLine.initial?
    -- The lines beside a large first letter only start where it ends.
    let own := if letters.isEmpty then own else own.map fun line =>
      let beside? := letters.find? fun letter => letter.rise - 0.5 * line.size < line.rise && line.rise < letter.high
      beside?.elim line fun letter => { line with left := min line.left letter.left }
    let own := own.mapIdx fun index line =>
      if line.isRow && (own[index + 1]?.any line.isStretched || (index > 0 && own[index - 1]?.any line.isStretched)) then
        { line with pieces := line.pieces.map fun piece => { piece with text := piece.text.map fun c => if c == '\t' then ' ' else c } }
      else line
    let leading := leading own
    let hangsAt := hangsAt? own
    for line in own, within in [0:own.size] do
      let index := block.first + within
      let mut pieces := #[]
      for piece in line.pieces do
        pieces := pieces.push { piece with start := length }
        text := text ++ piece.text
        length := length + piece.length
      let mut low := line.low
      if let some next := lines[index + 1]? then
        let isLast := index + 1 == block.stop
        let isEnd :=
          if isLast then
            -- A paragraph can go on in the next column.
            let margin := (own[within - 1]?.map (·.stop)).getD line.stop
            line.isRow || next.isRow || (line.size - next.size).abs > 0.02 * line.size || own.size < 2 ||
              line.stop + 1.5 * line.size < margin || !isWithin next line
          else endsParagraph own leading hangsAt within
        let isBroken := ["-", "–", "—", "־"].any fun dash => text.endsWith dash && !text.endsWith s!" {dash}"
        text := text.push (if isEnd then '\n' else if isBroken then wordBreak else ' ')
        length := length + 1
        if !isLast && drop line next < 1.3 * leading && next.high < line.rise && next.high > line.low - 0.7 * line.size then
          low := next.high
      set := set.push { line with pieces, low }
  return { text, length, lines := set, blocks }

def ofSpans (spans : Array TextSpan) : PageText :=
  ofLines <| (spans.filterMap TextLine.ofSpan?).foldl addLine #[]

/-- A word as it is compared with others, small and without accents. -/
def plainly (word : String) : String := word.map fun c => Letters.small (Letters.plain c)

/-- Adds the words of a page, but not those that the end of a line divides. -/
def addWords (words : Std.HashSet String) (page : PageText) : Std.HashSet String :=
  let parts := (plainly page.text).split fun c => !(isSmallLetter c || c.isDigit || c == '-' || c == wordBreak)
  parts.fold (init := words) fun words part =>
    let part := part.copy
    if part.contains wordBreak || part.endsWith "-" then words
    else if part.contains '-' then (part.splitOn "-").foldl .insert (words.insert part)
    else words.insert part

/-- Whether a hyphen at the end of a line belongs to the word there. If not, it only shows that the word goes on. -/
def keepsHyphen (words : Std.HashSet String) (line next : String) : Bool :=
  let isPart (c : Char) : Bool := isLetter c || c.isDigit || c == '-'
  let start := plainly (.ofList (line.toList.reverse.takeWhile isPart).reverse)
  let rest := plainly (next.takeWhile isLetter).copy
  if words.contains (start ++ rest) then false
  else !next.front?.any isSmallLetter || !start.back?.any isLetter || start.contains '-' || words.contains s!"{start}-{rest}" ||
    (start.length ≥ 3 && words.contains start && words.contains rest)

/-- What is copied for the characters from `start` to `stop`. The words of the pages around tell which hyphens stay. -/
def copied (page : PageText) (words : Std.HashSet String) (start stop : Nat) : String :=
  let passage := String.ofList ((page.text.toList.drop start).take (stop - start))
  match passage.splitOn s!"-{wordBreak}" with
  | [] => ""
  | first :: others =>
    let text := others.foldl (init := first) fun text next => s!"{text}{if keepsHyphen words text next then "-" else ""}{next}"
    .ofList (text.toList.filter (· != wordBreak))

/-! ### Where the text is -/

/-- The first of some things for which `measure` is least. -/
def closest? {α : Type} (things : Array α) (measure : α → Float) : Option α :=
  (things.foldl (init := (none : Option (α × Float))) fun best thing =>
    let distance := measure thing
    if best.all (distance < ·.2) then some (thing, distance) else best).map (·.1)

/-- How far a place is from a range. -/
def beyond (low high place : Float) : Float := max 0 (max (low - place) (place - high))

/-- How far a line is from a point in its space: above and below it, and to the sides. -/
def away (line : TextLine) (x y : Float) : Float × Float :=
  let own := (beyond line.low line.high y, beyond line.left line.right x)
  match line.initial? with
  | some letter => if own.1 > 0 && beyond (line.feet letter) letter.high y == 0 then (0, beyond letter.left letter.right x) else own
  | none => own

/-- The line that a point of the page belongs to, and the point in the space of that line. To the left and to the right of
a paragraph that is the one at the same height. -/
def lineAt? (page : PageText) (x y : Float) : Option (TextLine × Float × Float) := do
  let distance (block : TextBlock) : Float :=
    let (x, y) := (page.lines.getD block.first default).locate x y
    let (dx, dy) := (beyond block.left block.right x, beyond block.low block.high y)
    dx * dx + dy * dy
  let least := page.blocks.foldl (fun least block => min least (distance block)) (1 / 0)
  let near := (page.blocks.filter (distance · ≤ least)).flatMap fun block => page.lines.extract block.first block.stop
  let line ← closest? near fun line =>
    let (x, y) := line.locate x y
    let (above, beside) := away line x y
    1000 * above + beside
  return (line, line.locate x y)

/-- The place in the text that is closest to a point of the page. -/
def positionAt (page : PageText) (x y : Float) : Nat :=
  let position := do
    let (line, x, y) ← page.lineAt? x y
    let piece ← closest? line.pieces fun piece => beyond piece.left piece.right x + beyond piece.low piece.high y
    let index := (Array.range piece.length).find? fun index =>
      let middle := (piece.edges.getD index 0 + piece.edges.getD (index + 1) 0) / 2
      if piece.isFromRight then middle < x else x < middle
    return piece.start + index.getD piece.length
  position.getD 0

/-- Whether there is text at a point of the page. -/
def isAt (page : PageText) (x y : Float) : Bool :=
  (page.lineAt? x y).any fun (line, x, y) => let (above, beside) := away line x y; above == 0 && beside < 2

/-- The corners of a box around some text on one line. -/
abbrev Box := List (Float × Float)

/-- Boxes around the text in some ranges of positions, which are in order. Each has one for every line that it is on, or several where
some of the line is read from the right and some from the left, and one more for a large first letter. -/
def boxes (page : PageText) (ranges : Array (Nat × Nat)) : Array Box := Id.run do
  let mut boxes := #[]
  let mut next := 0
  for line in page.lines do
    let first := (line.pieces[0]?.map (·.start)).getD 0
    let last := (line.pieces.back?.map (·.stop)).getD 0
    while (ranges[next]?).any (·.2 ≤ first) do next := next + 1
    let mut index := next
    while (ranges[index]?).any (·.1 < last) do
      let (start, stop) := ranges.getD index default
      let covered := line.pieces.filter fun piece => start < stop && piece.start < stop && start < piece.stop
      let initial := line.initial?
      let (large, covered) := covered.partition fun piece => initial.any (·.start == piece.start)
      let isMixed := line.pieces.any (·.isFromRight)
      let sides (piece : TextPiece) : Float × Float :=
        let (first, second) := (piece.edges.getD (start - piece.start) 0, piece.edges.getD (min piece.length (stop - piece.start)) 0)
        (min first second, max first second)
      let parts := covered.foldl (init := #[]) fun (parts : Array (Float × Float)) piece =>
        let (left, right) := sides piece
        match parts.back? with
        | some (left', right') =>
          if !isMixed || (left ≤ right' + 0.1 && left' ≤ right + 0.1) then parts.pop.push (min left left', max right right') else parts.push (left, right)
        | none => #[(left, right)]
      let { a, b, c, d, e, f } := line.place
      let corner (x y : Float) : Float × Float := (x * a + y * c + e, x * b + y * d + f)
      let box (left right low high : Float) : Box := [corner left low, corner right low, corner right high, corner left high]
      for piece in large do
        let (left, right) := sides piece
        boxes := boxes.push (box left right (line.feet piece) piece.high)
      for (left, right) in parts do
        let right := if stop > last && !isMixed then max right line.right else right
        boxes := boxes.push (box left right line.low line.high)
      index := index + 1
  return boxes

/-- An outline of some boxes, as SVG has paths, in hundredths of a point. -/
def outlineOf (boxes : Array Box) : String :=
  let hundredths (length : Float) : String := toString (length * 100).round.toInt64
  boxes.foldl (init := "") fun path box =>
    let corners := box.map fun (x, y) => s!"{hundredths x} {hundredths y}"
    s!"{path}M{"L".intercalate corners}Z"

/-- An outline of the text in some ranges. -/
def outline (page : PageText) (ranges : Array (Nat × Nat)) : String := outlineOf (page.boxes ranges)

/-! ### Words and paragraphs -/

/-- Whether a character is part of a word. -/
def isWordly (c : Char) : Bool :=
  let code := c.toNat
  if code < 0x80 then c.isAlphanum
  else c == wordBreak || c == 'ª' || c == 'µ' || c == 'º' ||
    (code ≥ 0xc0 && c != '×' && c != '÷' && !(0x2000 ≤ code && code < 0x2c00) && !(0x3000 ≤ code && code < 0x3040))

/-- The word around a place, or whatever else is there. An apostrophe inside a word belongs to it, and so do the point in a
number and the hyphen at the end of a line. -/
def wordAround (page : PageText) (position : Nat) : Nat × Nat :=
  let text := page.text.toList.toArray
  let isAt (test : Char → Bool) (index : Nat) : Bool := text[index]?.any test
  let isWithin (index : Nat) : Bool :=
    let isBetween (test : Char → Bool) : Bool := index > 0 && isAt test (index - 1) && isAt test (index + 1)
    isAt isWordly index || (isAt (fun c => c == '\'' || c == '’') index && isBetween isWordly) ||
      (isAt (fun c => c == '.' || c == ',') index && isBetween (·.isDigit)) || (isAt (· == '-') index && isAt (· == wordBreak) (index + 1))
  let test := if isWithin position || (position > 0 && isWithin (position - 1)) then isWithin
    else fun index => index < text.size && !isWithin index && isAt (· != '\n') index &&
      isAt (·.isWhitespace) index == isAt (·.isWhitespace) (if position < text.size then position else position - 1)
  let start := ((List.range position).reverse.takeWhile test).length
  let stop := ((List.range' position (text.size - position)).takeWhile test).length
  (position - start, position + stop)

/-- The numbers that the glyphs of some characters have on the page. What only the layout adds has none. -/
def numbersIn (page : PageText) (start stop : Nat) : Array Nat :=
  page.lines.flatMap fun line => line.pieces.flatMap fun piece =>
    piece.numbers.extract (start - piece.start) (stop - piece.start)

/-- The characters of a glyph. If the page has no text for it, they are those of the glyph with the closest number. -/
def charactersOf? (page : PageText) (number : Nat) : Option (Nat × Nat) := do
  let all := page.lines.flatMap fun line => line.pieces.flatMap fun piece =>
    (piece.text.toList.toArray.zip piece.numbers).mapIdx fun index (c, number) => (piece.start + index, c, number)
  let letters := all.filter fun (_, c, _) => !c.isWhitespace
  let (start, _, number) ← closest? letters fun (_, _, other) => (max number other - min number other).toFloat
  return (start, start + (letters.filter fun (position, _, other) => other == number && start ≤ position).size)

/-- Where each paragraph starts and stops. -/
def paragraphs (page : PageText) : Array (Nat × Nat) :=
  ((page.text.splitOn "\n").foldl (init := (#[], 0)) fun (found, start) paragraph =>
    let stop := start + paragraph.length
    (found.push (start, stop), stop + 1)).1

/-- The paragraph around a place. -/
def paragraphAround (page : PageText) (position : Nat) : Nat × Nat :=
  let text := page.text.toList
  let start := ((text.take position).reverse.takeWhile (· != '\n')).length
  let stop := ((text.drop position).takeWhile (· != '\n')).length
  (position - start, position + stop)

end PageText

end Web

import Pdf.Fill

/-! Showing text. -/

namespace Pdf

/-- Adds the text of a glyph, which moves the pen by `distance` in all. The letters of a ligature share its width. -/
def TextSpan.add (span : TextSpan) (letters : String) (width distance : Float) (number : Nat) : TextSpan :=
  let count := letters.length
  let ends := count.fold (init := span.ends) fun index _ ends =>
    ends.push (span.width + width * (index + 1).toFloat / count.toFloat)
  { span with
    text := span.text ++ letters, width := span.width + distance, ends
    numbers := count.fold (init := span.numbers) fun _ _ numbers => numbers.push number }

/-- Where a point of the page is along a span and above it, in units of the font size. -/
def TextSpan.locate (span : TextSpan) (x y : Float) : Float × Float :=
  let { a, b, e, f, .. } := span.place
  let square := a * a + b * b
  (((x - e) * a + (y - f) * b) / square, ((x - e) * b - (y - f) * a) / square)

/-- Adds a space for a gap, which belongs to the glyph before it. -/
def TextSpan.addSpace (span : TextSpan) (width : Float) : TextSpan := span.add " " width width (span.numbers.back?.getD 0)

/-- How wide the last letter is. -/
def TextSpan.lastWidth (span : TextSpan) : Float := span.ends.back?.getD 0 - span.ends.pop.back?.getD 0

/-- Makes a space at the end the sign that keeps two letters from joining. XeTeX shows a space for that, and then goes back. -/
def TextSpan.dropSpace (span : TextSpan) : TextSpan :=
  let { text, ends, .. } := span
  { span with text := (text.dropEnd 1).copy.push '\u200c', ends := ends.pop.push (ends.pop.back?.getD 0) }

/-- Gives a sign to the letter at an index. -/
def TextSpan.sign (span : TextSpan) (index : Nat) (sign : TextSpan) : TextSpan :=
  let { text, ends, numbers, .. } := span
  let letters := text.toList
  let place :=
    if letters[index]?.any Spelling.isFromRight then index
    else index + 1 + ((letters.drop (index + 1)).takeWhile Spelling.isSign).length
  let edge := if place == 0 then 0 else ends.getD (place - 1) 0
  { span with
    text := .ofList (letters.take place ++ sign.text.toList ++ letters.drop place)
    ends := ends.extract 0 place ++ .replicate sign.numbers.size edge ++ ends.extract place ends.size
    numbers := numbers.extract 0 place ++ sign.numbers ++ numbers.extract place numbers.size }

namespace Canvas

/-- How far along a line and across it, in units of the font size, the end of one span is from the start
of the next. -/
def gapBetween (first second : TextSpan) : Float × Float :=
  let (along, across) := first.locate second.place.e second.place.f
  (along - first.width, across)

/-- A letter that a sign could belong to. -/
structure Owner where
  isNext : Bool
  index : Nat
  /-- How far from it the sign is, in units of the font size. -/
  distance : Float

/-- Gives signs to letters of the spans before and after them, and returns those that belong to none. A sign is over its letter, and it
was shown right beside it: after most letters, but before those that are read from right to left if the letters go to the right. -/
def giveSigns (signs : Array Sign) (before next : TextSpan) : Array TextSpan × TextSpan × TextSpan :=
  let isBackwards := !before.text.isEmpty && (before.locate next.place.e next.place.f).1 < 0
  signs.foldl (init := (#[], before, next)) fun (alone, before, next) { span := sign, x, y } =>
    let isFromRight := Spelling.isRightToLeft sign.text
    let owners (span : TextSpan) (isNext : Bool) : List Owner :=
      let (along, above) := span.locate x y
      let letters := span.text.toList.zipIdx.filter fun (letter, _) =>
        letter != ' ' && !Spelling.isSign letter && Spelling.isFromRight letter == isFromRight
      let nearest := if isNext then letters.head? else letters.getLast?
      let isLikely := isNext == (isFromRight && !isBackwards)
      if above.abs > 1.2 then [] else letters.map fun (_, index) =>
        let (start, stop) := (if index == 0 then 0 else span.ends.getD (index - 1) 0, span.ends.getD index 0)
        let distance := max 0 (max (start - along) (along - stop))
        { isNext, index, distance := if isLikely && nearest.any (·.2 == index) then distance - 0.3 else distance }
    let closest? := (owners before false ++ owners next true).foldl (init := none) fun (best? : Option Owner) owner =>
      if best?.all (owner.distance < ·.distance) then some owner else best?
    match closest?.filter (·.distance < 0.3) with
    | some { isNext := true, index, .. } => (alone, before, next.sign index sign)
    | some { index, .. } => (alone, before.sign index sign, next)
    | none => (alone.push sign, before, next)

/-- Gives the signs that wait to letters, of which `text` has those before them. What the file replaces does not mix with the text before it.
Returns the signs that belong to no letter, and the text on both sides. -/
def settleSigns (canvas : Canvas) (text : Array TextSpan) (next : TextSpan) : Array TextSpan × Array TextSpan × TextSpan :=
  let { signs, marks, .. } := canvas
  if signs.isEmpty then (#[], text, next)
  else if text.isEmpty || (marks.findSome? (·.actualText?)).any (·.2 == text.size) then
    let (alone, _, next) := giveSigns signs { text := "", width := 0, place := {} } next
    (alone, text, next)
  else
    let (alone, before, next) := giveSigns signs text.back! next
    (alone, text.pop.push before, next)

/-- Gaps at least this wide, in units of the font size, separate words. -/
def wordGap : Float := 0.15

/-- What starts this far from the last letter is not seen as part of the same line. -/
def farGap : Float := 3

/-- Ends the current span. When it continues the line of the span before, that one takes in the gap
between them as a space. -/
def endSpan (canvas : Canvas) : Canvas :=
  let { span, text, .. } := canvas
  if span.text.isEmpty then canvas
  else
    let canvas := { canvas with span := { text := "", width := 0, place := {} }, text := #[] }
    let (alone, text, span) := canvas.settleSigns text span
    let canvas := { canvas with signs := #[] }
    let text := match text.back? with
      | some last =>
        let (along, across) := gapBetween last span
        -- Some gaps are just as wide as that, which places on the page do not tell exactly.
        if across.abs < 0.3 && wordGap - 1e-6 < along && along < farGap && !last.text.endsWith " " then
          text.pop.push (last.addSpace along)
        else text
      | none => text
    { canvas with text := (text ++ alone).push span }

/-- Ends the current span, after which no letters come that signs could belong to. -/
def endSigns (canvas : Canvas) : Canvas :=
  let canvas := canvas.endSpan
  if canvas.signs.isEmpty then canvas
  else
    let { text, .. } := canvas
    let canvas := { canvas with text := #[] }
    let (alone, text, _) := canvas.settleSigns text { text := "", width := 0, place := {} }
    { canvas with signs := #[], text := text ++ alone }

/-- Makes `letters` the text of all spans from number `first` on. They are spread evenly from the start of the first one to the end of
the last, unless there are just as many as before. If there are none, a span without text is left, so that no space is seen there. -/
def replaceText (letters : String) (first : Nat) (canvas : Canvas) : Canvas :=
  let { text, .. } := canvas
  let canvas := { canvas with text := #[] }
  let spans : Array TextSpan := text.extract first text.size
  let text := text.shrink first
  match spans[0]? with
  | none => { canvas with text }
  | some start =>
    let along (span : TextSpan) (x : Float) : Float := (start.locate (span.place.applyX x 0) (span.place.applyY x 0)).1
    let width := spans.foldl (init := 0) fun width span => max width (along span span.width)
    let ends := spans.foldl (init := #[]) fun ends span => span.ends.foldl (init := ends) fun ends stop =>
      ends.push (max (along span stop) (ends.back?.getD 0))
    let numbers := spans.flatMap (·.numbers)
    let count := letters.length
    let (ends, numbers) := if ends.size == count then (ends, numbers) else
      ((Array.range count).map fun index => width * (index + 1).toFloat / count.toFloat,
        (Array.range count).map fun index => numbers.getD ((2 * index + 1) * numbers.size / (2 * count)) 0)
    { canvas with text := text.push { start with text := letters, width, ends, numbers } }

/-- Moves the pen by a distance in the space of the text matrix. -/
def advance (right up : Float) (canvas : Canvas) : Canvas :=
  { canvas with textMatrix := Matrix.translate right up * canvas.textMatrix }

/-- Going back this far, in units of the font size, puts the next character over the last one, as TeX does for accents. -/
def overlap : Float := -0.2

/-- Moves the pen by a number of an array of strings, in thousandths of the font size. A wide gap stands
for a space. Whether one is for a letter or for a sign above it shows with what comes next. -/
def adjust (amount : Float) (canvas : Canvas) : Canvas :=
  let { size, stretch, face, .. } := canvas.graphics
  let isVertical := face.any (·.isVertical)
  let gap := (if isVertical then amount else -amount) / 1000
  let isUndone := gap < 0 && canvas.span.text.endsWith " " && gap < -0.7 * canvas.span.lastWidth
  let canvas := if isUndone then { canvas with span := canvas.span.dropSpace } else canvas
  let canvas :=
    if canvas.span.text.isEmpty then canvas
    else if gap ≥ wordGap || gap ≤ overlap && !isUndone then canvas.endSpan
    else { canvas with span := { canvas.span with width := canvas.span.width + gap } }
  if isVertical then canvas.advance 0 (-gap * size) else canvas.advance (gap * size * stretch) 0

/-- The index of an outline on this page, which it is added to if it is new. -/
def useGlyph (font code : Nat) (outline : Path) (canvas : Canvas) : Nat × Canvas :=
  match canvas.glyphIndex[(font, code)]? with
  | some index => (index, canvas)
  | none =>
    let index := canvas.glyphs.size
    (index, { canvas.spend outline.size with
      glyphs := canvas.glyphs.push { outline }, glyphIndex := canvas.glyphIndex.insert (font, code) index })

/-- Draws an outline as the text rendering mode says to: filled, stroked, added to the clip, or some of
these. -/
def drawOutline (run : Run) (context : Context) (font code : Nat) (outline : Path) (place : Matrix)
    (canvas : Canvas) : Canvas :=
  if outline.isEmpty then canvas
  else
    let { mode, fill, fillAlpha, .. } := canvas.graphics
    let canvas :=
      if mode % 4 == 0 || mode % 4 == 2 then
        match fill with
        | .plain color =>
          let (index, canvas) := canvas.useGlyph font code outline
          canvas.emit (.glyph index place (.solid (color.withAlpha fillAlpha)))
        | ink => canvas.fillPath run context (outline.transform place) .nonzero ink fillAlpha
      else canvas
    let canvas := if mode % 4 == 1 || mode % 4 == 2 then canvas.strokePath context (outline.transform place) else canvas
    if mode ≥ 4 then
      let { textClip, .. } := canvas
      let canvas := { canvas with textClip := #[] }
      { canvas with textClip := textClip ++ outline.transform place }
    else canvas

/-- Draws the glyph that a Type 3 font describes with operators. -/
def drawProgram (run : Run) (context : Context) (face : Face) (program : ByteArray) (place : Matrix)
    (canvas : Canvas) : Canvas :=
  let matrix := face.matrix * place
  let context := if face.resources.isEmpty then context else context.withResources face.resources
  canvas.nest matrix fun canvas => run { context with base := matrix } program canvas

/-- Where the baseline of text that runs down is, from the middle of its letters. They are as high above and below it as letters
often are. -/
def middle : Float := 0.38

/-- Counts a glyph or a picture that comes next. Its number is what comes back besides the canvas. -/
def countNext (canvas : Canvas) : Nat × Canvas :=
  if canvas.isApart then (canvas.shown - 1, canvas) else (canvas.shown, { canvas with shown := canvas.shown + 1 })

/-- Shows one character and moves past it. -/
def showCode (run : Run) (context : Context) (face : Face) (code length : Nat) (canvas : Canvas) : Canvas :=
  let (number, canvas) := canvas.countNext
  let { matrix, size, characterSpacing, wordSpacing, stretch, rise, mode, .. } := canvas.graphics
  let onPage (place : Matrix) : Matrix := place * canvas.textMatrix * matrix
  let spacing := characterSpacing + (if code == 32 && length == 1 then wordSpacing else 0)
  let { width, text := character, shape, drop? } := face.characters.get code
  /- Text that runs down is a line that is turned to the right, for all but those who draw it. -/
  let (place, line, length, spacing, right, up) := match drop? with
    | none =>
      let place := onPage { a := size * stretch, d := size, f := rise }
      (place, place, width, spacing, (width * size + spacing) * stretch, 0)
    | some { height, left, top } =>
      (onPage { a := size * stretch, d := size, e := -left * size * stretch, f := rise - top * size },
        onPage { a := 0, b := -size, c := size * stretch, d := 0, e := -middle * size * stretch, f := rise },
        height, -spacing, 0, spacing - height * size)
  if canvas.isHidden then canvas.advance right up else
  let canvas :=
    match shape with
    | .outline outline => canvas.drawOutline run context face.id code outline place
    | .program program => if mode == 3 then canvas else canvas.drawProgram run context face program place
    | .missing =>
      if mode % 4 == 3 || character.isEmpty then canvas
      else
        let { fill, fillAlpha, stroke, strokeAlpha, .. } := canvas.graphics
        let (ink, alpha) := if mode % 4 == 1 then (stroke, strokeAlpha) else (fill, fillAlpha)
        match ink with
        | .plain color | .pattern _ color =>
          canvas.emit (.text { text := character, width, place } face.system (.solid (color.withAlpha alpha)))
  let { span, .. } := canvas
  let start : TextSpan := { text := "", width := 0, place := line }
  let canvas := { canvas with span := start }
  let span := if span.text.isEmpty then start else span
  /- Where the file says what text really is, glyphs without a text have a place, too. -/
  let letters := if character.isEmpty && canvas.marks.any (·.actualText?.isSome) then "\ufffd" else character
  if letters.front?.any Spelling.isSign && letters.toList.all Spelling.isSign then
    let canvas := { canvas with span := { span with width := span.ends.back?.getD 0 } }.endSpan
    let (x, y) := match shape with
      | .outline outline => if outline.isEmpty then (0, 0) else outline.bounds.middle
      | _ => (width / 2, 0)
    let sign := { span := start.add letters length length number, x := place.applyX x y, y := place.applyY x y }
    { canvas with signs := canvas.signs.push sign }.advance right up
  else
  let canvas := { canvas with span := span.add letters length (length + if size == 0 then 0 else spacing / size) number }
  canvas.advance right up

def showString (run : Run) (context : Context) (text : ByteArray) (canvas : Canvas) : Canvas :=
  match canvas.graphics.face with
  | none => canvas
  | some face => (face.split text).foldl (init := canvas) fun canvas (code, length) =>
      if canvas.budget == 0 then canvas.leaveOut else (canvas.spend 1).showCode run context face code length

/-- Shows an array of strings and the adjustments between them. -/
def showItems (run : Run) (context : Context) (items : Array Object) (canvas : Canvas) : Canvas :=
  items.foldl (init := canvas) fun canvas item =>
    match item with
    | .string text => canvas.showString run context text
    | item => canvas.adjust (item.toFloat?.getD 0)

def setTextMatrix (matrix : Matrix) (canvas : Canvas) : Canvas :=
  { canvas.endSpan with textMatrix := matrix, lineMatrix := matrix }

/-- Starts a line at a place given from where the last one started. -/
def moveLine (x y : Float) (canvas : Canvas) : Canvas :=
  canvas.setTextMatrix (Matrix.translate x y * canvas.lineMatrix)

def nextLine (canvas : Canvas) : Canvas := canvas.moveLine 0 (-canvas.graphics.leading)

/-- Ends a text object, clipping to the text that was shown for that. -/
def endText (canvas : Canvas) : Canvas :=
  let canvas := canvas.endSpan
  let path := canvas.textClip
  if path.isEmpty then canvas else { canvas with textClip := #[] }.clip path .nonzero

end Canvas

end Pdf

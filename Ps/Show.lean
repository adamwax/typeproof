import Ps.Letters

/-! Showing text. -/

namespace Ps

open Pdf (Matrix Path Rectangle)

/-! ## Glyphs that a program draws -/

/-- Runs something with a graphics state of its own, and goes back to the one before however that ends. The answer is what the
program said of the glyph that it drew, if it did. -/
def walled (change : Graphics → Graphics) (action : M Unit) : M (Option Cell) := do
  pushSaved .wall
  let outer ← modifyGet fun s => (s.page.cell, s.withPage fun page => { page with graphics := change page.graphics, cell := none })
  let failure ← fun s =>
    match action s with
    | .ok _ s => .ok none s
    | .error signal s => .ok (some signal) s
  let { saved, cell, .. } := (← get).page
  popSaved ((saved.takeWhile (·.1 != .wall)).length + 1)
  modify fun s => s.withPage fun page => { page with cell := outer }
  if let some signal := failure then throw signal
  return cell

/-- Runs something that paints on a canvas of its own. -/
def withCanvas (canvas : Canvas) (area : Rectangle) (change : Graphics → Graphics) (action : M Unit) : M (Canvas × Option Cell) := do
  let (outer, outerArea, outerBase, unfinished) ← modifyGet fun s =>
    ((s.page.canvas, s.page.area, s.page.base, s.page.unfinished), s.withPage fun page =>
      { page with canvas, area, base := (change page.graphics).matrix, unfinished := [] })
  let outcome ← fun s =>
    match walled change action s with
    | .ok cell s => .ok (.ok cell) s
    | .error signal s => .ok (.error signal) s
  let inner := (← get).page.outermost
  modify fun s => s.withPage fun page => { page with canvas := outer, area := outerArea, base := outerBase, unfinished }
  match (outcome : Except Signal (Option Cell)) with
  | .ok cell => return (inner, cell)
  | .error signal => throw signal

def everywhere : Rectangle := { left := -1e9, low := -1e9, right := 1e9, high := 1e9 }

/-- Runs the procedure that draws a glyph. -/
def runGlyph (run : Run) (face : Face) (glyph : Nat) : M Unit := do
  push (.dict face.font)
  push ((numberOf? glyph).elim (.name glyph false) fun number => .int number)
  run (face.procedure.getD .null)

/-- Draws a glyph once, for all places that it appears in. One that brings its own colours gets no object, and is drawn anew
each time. -/
def drawnGlyph (run : Run) (face : Face) (glyph : Nat) : M GlyphUse := do
  let program := (← get).page.resources.programs.getD face.program default
  if let some use := program.glyphs[glyph]? then return use
  let .drawn scale := program.outlines | fail "invalidfont"
  let unknown : Settings := { fill := none, line := none, stroke := none }
  let place (g : Graphics) : Graphics :=
    { g with matrix := .scale scale scale, clip := [], path := #[], point := none, transfer := #[] }
  let (canvas, cell) ← withCanvas { settings := unknown, places := 2 } everywhere place (runGlyph run face glyph)
  let some cell := cell | fail "invalidfont"
  let name ← match numberOf? glyph with
    | some code => nameAt face code
    | none => pure glyph
  let use : GlyphUse := { width := cell.width, height := cell.height, down := cell.down, name }
  if !cell.isShape then return ← noteGlyph face glyph use
  let { left, low, right, high } := cell.box
  let header : Canvas := { places := 2 }
  let header := [cell.width, cell.height, left, low, right, high].foldl (init := header) fun header value => header.num (value * scale)
  let content := (header.write "d1\n").out ++ canvas.finish.out
  noteGlyph face glyph { use with object := ← newObject (deflated {} content) }

/-! ## Measuring -/

/-- Whether text in the current font runs from the top to the bottom. -/
def runsDown : M Bool := do
  let some font := (← graphics).font | return false
  let some (.int 1) ← entry? font "WMode" | return false
  return true

/-- What a program says of a glyph in one of the dictionaries that change how fonts are measured. -/
def metricsOf? (metrics : Option Value) (glyph : Nat) : M (Option (Array Float)) := do
  let some (.dict block) := metrics | return none
  match ← find? block ((numberOf? glyph).elim (glyph * 8) fun number => Value.intKey number) with
  | some (.array span _) => return some ((← items span).map Value.asFloat)
  | some value => return value.toFloat?.map (#[0, ·])
  | none => return none

/-- What a glyph does in text that runs down. A font that says nothing of it is shown as elsewhere, but CIDFonts have a usual
way. -/
def downMetrics? (face : Face) (glyph : Nat) (use : GlyphUse) : M (Option DownMetrics) := do
  if let some #[width, height, left, top] ← metricsOf? (← entry? face.font "Metrics2") glyph then
    return some { width, height, left, top }
  if use.down.isSome || !face.isCid || face.procedure.isSome then return use.down
  let size := ((← get).page.resources.programs.getD face.program default).outlines.unitsPerSize
  return some { width := 0, height := -size, left := use.width / 2, top := 0.88 * size }

/-- What it takes to put a character in its place. -/
structure Measured where
  use : GlyphUse
  /-- Where the pen is on the glyph, in the font's own units. -/
  pen : Float × Float := (0, 0)
  /-- How far the character moves the pen, in the program's coordinates. -/
  step : Float × Float

def measure (run : Run) (letter : Letter) (isDown : Bool) : M Measured := do
  let { face, glyph, .. } := letter
  let step (width height : Float) : Float × Float :=
    (face.matrix.a * width + face.matrix.c * height, face.matrix.b * width + face.matrix.d * height)
  let use ← if face.procedure.isSome then drawnGlyph run face glyph else outlinedGlyph face glyph
  if isDown then
    if let some { width, height, left, top } ← downMetrics? face glyph use then
      return { use, pen := (left, top), step := step width height }
  match ← metricsOf? (face.metrics.map .dict) glyph with
  | some #[_, _, width, height] => return { use, step := step width height }
  | some #[_, width] => return { use, step := step width 0 }
  | _ => return { use, step := step use.width use.height }

/-- How far a string would move the pen. -/
def stringWidth (run : Run) (bytes : ByteArray) : M (Float × Float) := do
  let isDown ← runsDown
  let mut right := 0
  let mut up := 0
  for letter in ← lettersOf bytes do
    spend 4
    let { step := (x, y), .. } ← measure run letter isDown
    right := right + x
    up := up + y
  return (right, up)

/-! ## Showing -/

/-- A rectangle around all glyphs of a font, measured in its size. Many fonts have none, or one that is too small. -/
def reachOf (outlines : Outlines) : Rectangle :=
  let usual : Rectangle := { left := -0.5, low := -0.5, right := 1.5, high := 1.5 }
  let edges := match outlines with
    | .standard name => (PrinterFont.standardBox name).map (.ofInt · / 1000)
    | .type1 font => font.boundingBox.toArray.map (·.toFloat / 1000)
    | .trueType _ font => font.boundingBox.toArray
    | .drawn _ => #[]
  (Rectangle.ofFloats? edges).elim usual usual.join

/-- Draws a character with the pen at a place on the page, and returns how far that moves the pen in the program's
coordinates. -/
def showLetter (run : Run) (letter : Letter) (isDown : Bool) (x y : Float) : M (Float × Float) := do
  let { face, glyph, code, .. } := letter
  let onPage := face.matrix * (← graphics).matrix
  let { use, pen := (left, top), step } ← measure run letter isDown
  let x := x - onPage.a * left - onPage.c * top
  let y := y - onPage.b * left - onPage.d * top
  if face.procedure.isSome && use.object == 0 then
    let place (g : Graphics) : Graphics := { g with matrix := { onPage with e := x, f := y }, path := #[], point := none }
    discard <| walled place (runGlyph run face glyph)
  else if use.isKnown then
    /- CIDs are too many for the codes of a simple font. -/
    let code := if face.isCid then use.order % 256 else code
    let { outlines, .. } := (← get).page.resources.programs.getD face.program default
    let units := outlines.unitsPerSize
    let (font, place) ← modifyGet fun s =>
      let (font, place, resources) := s.page.resources.place face.program glyph code
      ((font, place), s.withPage fun page => { page with resources })
    let shape := { onPage with a := onPage.a * units, b := onPage.b * units, c := onPage.c * units, d := onPage.d * units }
    paint fun g canvas =>
      let canvas := if face.procedure.isSome then canvas.setPaint g.paint true else canvas
      canvas.glyph font place shape x y (use.width * 1000 / units) (reachOf outlines) g.paint g.clip
  return step

def movePen (right up : Float) : M Unit := updateGraphics fun g =>
  let { a, b, c, d, .. } := g.matrix
  let (x, y) := g.point.getD (0, 0)
  g.moveTo (x + a * right + c * up) (y + b * right + d * up)

/-- Shows characters. `advance` says how far each moves the pen, given its place among them, its number, and how far it would,
and `after` runs once it has. -/
def showLetters (run : Run) (letters : Array Letter) (advance : Nat → Nat → Float × Float → Float × Float := fun _ _ step => step)
    (after : Nat → M Unit := fun _ => return) : M Unit := do
  let isDown ← runsDown
  for letter in letters, index in [0:letters.size] do
    spend 4
    let (x, y) ← needPoint
    let (right, up) := advance index letter.whole (← showLetter run letter isDown x y)
    movePen right up
    after index

/-- Leads every outline back to its start before it is closed. Packages that go through the lines of a path would miss the last one otherwise,
and Ghostscript has it, too. -/
def withLastLines (path : Path) : Path :=
  let start : Path × (Float × Float) × (Float × Float) := (#[], (0, 0), (0, 0))
  (path.foldl (init := start) fun (out, start, point) segment =>
    match segment with
    | .move x y => (out.push segment, (x, y), (x, y))
    | .line x y | .curve _ _ _ _ x y => (out.push segment, start, (x, y))
    | .close => ((if point == start then out else out.push (.line start.1 start.2)).push .close, start, start)).1

/-- Adds the outlines of a string to the path. -/
def outlineString (run : Run) (bytes : ByteArray) : M Unit := do
  let isDown ← runsDown
  let start ← needPoint
  let mut point := start
  for letter in ← lettersOf bytes do
    let { use, pen := (left, top), step := (right, up) } ← measure run letter isDown
    let { matrix, .. } ← graphics
    let name := glyphText (← get).memory.names letter.glyph
    let shape ← match ((← get).page.resources.programs.getD letter.face.program default).outlines with
      | .type1 font =>
        match font.outline? name with
        | some (.ok outline) => pure outline.path
        | _ => pure #[]
      /- What is known of a glyph without its outline is how wide it is. A box as high as a letter helps programs that only
      want to know how much room there has to be. -/
      | .standard _ => pure (if use.isKnown then ({ left := 0, low := 0, right := use.width, high := 700 } : Rectangle).path else #[])
      | .trueType _ font => pure (font.outline use.object)
      | .drawn _ => pure #[]
    spend shape.size
    let onPage := letter.face.matrix * matrix
    let place := { onPage with e := point.1 - onPage.a * left - onPage.c * top, f := point.2 - onPage.b * left - onPage.d * top }
    updateGraphics (·.append ((withLastLines shape).transform place))
    checkLength
    point := (point.1 + matrix.a * right + matrix.c * up, point.2 + matrix.b * right + matrix.d * up)
  updateGraphics (·.moveTo point.1 point.2)

/-- Hands every character of a string to a procedure, with the font that has it as the current one. -/
def handLetters (run : Run) : M Unit := do
  let letters ← lettersOf (← bytesOf (← popString))
  let procedure ← popProcedure
  let isDown ← runsDown
  let { font, .. } ← graphics
  untilExit do for letter in letters do
    let { step := (right, up), .. } ← measure run letter isDown
    if some letter.face.font != font then setFont (← makeFont letter.face.font letter.face.above)
    push (.int letter.code)
    pushReal right
    pushReal up
    run procedure
  updateGraphics fun g => { g with font }

/-- Shows a glyph by its name or its CID. -/
def showGlyph (run : Run) : M Unit := do
  let some font := (← graphics).font | fail "invalidfont"
  let letter : Letter ← match ← pop with
    | .name name _ =>
      let face ← openFace font
      if face.procedure.isNone || face.isByName then pure { face, glyph := name, code := 0, whole := 0 }
      else
        let isIt (value : Value) : Bool := match value with
          | .name other _ => other == name
          | _ => false
        letterAt face (((← items face.encoding).findIdx? isIt).getD 0) 0
    | .int cid =>
      if cid < 0 then fail "rangecheck"
      let (face, cid) ← openCid font cid.toNat {}
      pure { face, glyph := numberKey cid, code := cid, whole := 0 }
    | _ => fail "typecheck"
  showLetters run #[letter]

def showing : Array Operator := #[
  calling "show" fun run => do showLetters run (← popLetters),
  calling "ashow" fun run => do
    let letters ← popLetters
    let y ← popFloat
    let x ← popFloat
    showLetters run letters fun _ _ (right, up) => (right + x, up + y),
  calling "widthshow" fun run => do
    let letters ← popLetters
    let special ← popInt
    let y ← popFloat
    let x ← popFloat
    showLetters run letters fun _ code (right, up) => if (code : Int) == special then (right + x, up + y) else (right, up),
  calling "awidthshow" fun run => do
    let letters ← popLetters
    let y ← popFloat
    let x ← popFloat
    let special ← popInt
    let specialY ← popFloat
    let specialX ← popFloat
    showLetters run letters fun _ code (right, up) =>
      if (code : Int) == special then (right + x + specialX, up + y + specialY) else (right + x, up + y),
  calling "kshow" fun run => do
    let bytes ← bytesOf (← popString)
    let letters ← lettersOf bytes
    let procedure ← popProcedure
    if letters.size != bytes.size then fail "invalidfont"
    showLetters run letters (after := fun index => do
      if index + 1 < bytes.size then
        push (.int (Pdf.Syntax.byteAt bytes index).toNat)
        push (.int (Pdf.Syntax.byteAt bytes (index + 1)).toNat)
        run procedure),
  calling "xshow" fun run => do placed run 1 fun values index => (values.getD index 0, 0),
  calling "yshow" fun run => do placed run 1 fun values index => (0, values.getD index 0),
  calling "xyshow" fun run => do placed run 2 fun values index => (values.getD (2 * index) 0, values.getD (2 * index + 1) 0),
  calling "stringwidth" fun run => do
    let (right, up) ← stringWidth run (← bytesOf (← popString))
    pushReal right
    pushReal up,
  calling "charpath" fun run => do
    discard popBool
    outlineString run (← bytesOf (← popString)),
  calling "glyphshow" showGlyph,
  calling "cshow" handLetters,
  plain "setcharwidth" do
    let values ← popFloats 2
    setCell { width := values.getD 0 0, height := values.getD 1 0 },
  plain "setcachedevice" do setShape (← popFloats 6) none,
  plain "setcachedevice2" do
    let values ← popFloats 10
    let value (index : Nat) : Float := values.getD index 0
    setShape (values.extract 0 6) (some { width := value 6, height := value 7, left := value 8, top := value 9 }),
  plain "setcachelimit" (discard pop),
  plain "setcacheparams" do drop ((← countToMark) + 1),
  plain "currentcacheparams" do
    push .mark
    for _ in [0:3] do pushInt 0,
  plain "cachestatus" do for _ in [0:7] do pushInt 0]
where
  popLetters : M (Array Letter) := do lettersOf (← bytesOf (← popString))
  placed (run : Run) (each : Nat) (step : Array Float → Nat → Float × Float) : M Unit := do
    let values ← numbersOf (← pop)
    let letters ← popLetters
    if values.size < each * letters.size then fail "rangecheck"
    showLetters run letters fun index _ _ => step values index
  setCell (cell : Cell) : M Unit := modify fun s => s.withPage fun page =>
    { page with cell := some cell, canvas := { page.canvas with isShape := page.canvas.isShape || (cell.isShape && page.canvas.settings.fill.isNone) } }
  setShape (values : Array Float) (down : Option DownMetrics) : M Unit := do
    let #[width, height, left, low, right, high] := values | fail "stackunderflow"
    setCell {
      width, height, down, isShape := true, box := { left, low, right, high }
      area := rectanglePath (← graphics).matrix left low (right - left) (high - low) }

end Ps

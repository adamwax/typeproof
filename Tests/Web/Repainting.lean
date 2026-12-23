import Tests.Web.Check
import Web.Painter

/-! A page of which only a part is painted again has to look as if all of it had been. -/

open Web

namespace WebTests

/-- What a canvas is set to. The clip is a box, because all shapes here are. -/
private structure Brush where
  matrix : Pdf.Matrix := {}
  fill : UInt64 := 0
  stroke : UInt64 := 0
  lineWidth : Float := 1
  alpha : UInt64 := hash (1 : Float)
  blend : String := "source-over"
  clip : Pdf.Rectangle := { left := 0, low := 0, right := 1e6, high := 1e6 }
deriving Inhabited

/-- A small canvas. Each cell knows what has been painted there, one thing after the other, though not how that looks. -/
private structure Paper where
  width : Nat
  cells : Array UInt64
  brush : Brush := {}
  saved : List Brush := []
  path : Pdf.Rectangle := default
deriving Inhabited

private def blankPaper (width height : Nat) : Paper := { width, cells := .replicate (width * height) 0 }

/-- What of a layer is seen from the one below. -/
private structure Desk where
  papers : List Paper := [blankPaper 0 0]
  outlines : Std.HashMap PathId Pdf.Rectangle := {}
  images : Std.HashMap ImageId UInt64 := {}

private def Paper.change (paper : Paper) (box : Pdf.Rectangle) (how : Nat → Nat → UInt64 → UInt64) : Paper :=
  let box := box.intersect paper.brush.clip
  let { width, cells, .. } := paper
  let isIn (x y : Nat) : Bool :=
    let (x, y) := (x.toFloat + 0.5, y.toFloat + 0.5)
    box.left < x && x < box.right && box.low < y && y < box.high
  let cells := cells.mapIdx fun index cell =>
    let (x, y) := (index % width, index / width)
    if isIn x y then how x y cell else cell
  { paper with cells }

private def Paper.paint (paper : Paper) (box : Pdf.Rectangle) (ink : UInt64) : Paper :=
  let { brush := { alpha, blend, .. }, .. } := paper
  paper.change box fun _ _ cell => mixHash cell (mixHash ink (mixHash alpha (hash blend)))

private def boxOf (box : Box) : Pdf.Rectangle :=
  { left := box.x, low := box.y, right := box.x + box.width, high := box.y + box.height }

private def boundsOf (path : Array Segment) : Pdf.Rectangle :=
  Pdf.Path.bounds (path.map fun
    | .move x y => .move x y
    | .line x y => .line x y
    | .curve x₁ y₁ x₂ y₂ x y => .curve x₁ y₁ x₂ y₂ x y
    | .close => .close)

private def inkOf (color : Color) : UInt64 := hash [color.red, color.green, color.blue, color.alpha]

/-- What is in a cell that has only been painted black, as a mask is where it lets nothing through. -/
private def black : UInt64 :=
  let paper := (blankPaper 1 1).paint { left := 0, low := 0, right := 1, high := 1 } (inkOf { red := 0, green := 0, blue := 0 })
  paper.cells.getD 0 0

private def Desk.draw (desk : Desk) (step : Draw) : Desk :=
  let paper := desk.papers.headD default
  let { brush, path, saved, .. } := paper
  let set (paper : Paper) : Desk := { desk with papers := paper :: desk.papers.tail }
  let use (brush : Brush) : Desk := set { paper with brush }
  match step with
  | .resize width height => set (blankPaper width height)
  | .save => set { paper with saved := brush :: saved }
  | .restore => set { paper with brush := saved.headD brush, saved := saved.tail }
  | .setTransform { a, b, c, d, e, f } => use { brush with matrix := { a, b, c, d, e, f } }
  | .fillColor color => use { brush with fill := inkOf color }
  | .strokeColor color => use { brush with stroke := inkOf color }
  | .lineWidth lineWidth => use { brush with lineWidth }
  | .alpha alpha => use { brush with alpha := hash alpha }
  | .blend blend => use { brush with blend }
  | .path segments => set { paper with path := (boundsOf segments).transform brush.matrix }
  | .clip _ => use { brush with clip := brush.clip.intersect path }
  | .clearRect box => set (paper.change ((boxOf box).transform brush.matrix) fun _ _ _ => 0)
  | .fillRect box => set (paper.paint ((boxOf box).transform brush.matrix) brush.fill)
  | .fill _ => set (paper.paint path brush.fill)
  | .stroke =>
    set (paper.paint (path.widen (brush.lineWidth / 2 * brush.matrix.scaleFactor)) (mixHash brush.stroke (hash brush.lineWidth)))
  | .paintPaths rule? isStroked paths => set <| paths.foldl (init := paper) fun paper (outline, x, y) =>
    let box := desk.outlines.getD outline default
    let place := box.transform (.translate x y * brush.matrix)
    let paper := if rule?.isSome then paper.paint place (mixHash brush.fill (hash [box.right, box.high])) else paper
    if isStroked then paper.paint (place.widen (brush.lineWidth / 2 * brush.matrix.scaleFactor)) (mixHash brush.stroke (hash brush.lineWidth)) else paper
  | .image image _ target _ => set (paper.paint ((boxOf target).transform brush.matrix) (desk.images.getD image 0))
  | .text text x y =>
    set (paper.paint ((boxOf { x, y := y - 100, width := 100 * text.length.toFloat, height := 100 }).transform brush.matrix) brush.fill)
  | .beginLayer width height _ => { desk with papers := blankPaper width height :: desk.papers }
  | .brightnessToAlpha => set { paper with cells := paper.cells.map fun cell => if cell == 0 || cell == black then 0 else mixHash cell 7 }
  | .endLayer x y => match desk.papers with
    | layer :: below :: others =>
      let cellAt (x' y' : Nat) : UInt64 :=
        let (x, y) := (x' - x.toUInt64.toNat, y' - y.toUInt64.toNat)
        if x < layer.width then layer.cells.getD (y * layer.width + x) 0 else 0
      let box := { x, y, width := layer.width.toFloat, height := (layer.cells.size / max 1 layer.width).toFloat }
      let below := below.change (boxOf box) fun x y cell =>
        let above := cellAt x y
        if below.brush.blend == "destination-in" then (if above == 0 || cell == 0 then 0 else mixHash cell above)
        else if above == 0 then cell else mixHash cell (mixHash above (mixHash below.brush.alpha (hash below.brush.blend)))
      { desk with papers := below :: others }
    | _ => desk
  | _ => desk

private def Desk.follow (desk : Desk) : Command → Desk
  | .savePath id path => { desk with outlines := desk.outlines.insert id (boundsOf path) }
  | .createImage id _ _ pixels => { desk with images := desk.images.insert id (hash pixels) }
  | .unpackImage id job => { desk with images := desk.images.insert id (hash job) }
  | .forgetImage id => { desk with images := desk.images.erase id }
  | .draw _ steps => steps.foldl Desk.draw desk
  | _ => desk

private def Desk.cells (desk : Desk) : Array UInt64 := (desk.papers.headD default).cells

/-- Something on a page. All sizes are whole points. -/
private inductive Item where
  | letter (shape left base size ink : Nat)
  /-- A shape that is filled, or stroked, or both, as the marks of a plot are. -/
  | mark (shape left base size ink : Nat) (isFilled : Bool) (width : Option Nat)
  | box (left top width height ink : Nat)
  | lines (left top width height ink : Nat)
  | picture (number left top size : Nat)
  /-- A letter in a font of the browser's own. -/
  | stranger (left base : Nat)
  | clipped (left top width height : Nat) (items : List Item)
  | group (isFaint : Bool) (items : List Item) (mask : Option (List Item))
deriving Inhabited, Repr

private partial def randomItem (depth : Nat := 2) : Check Item := do
  let left ← random 0 26
  let top ← random 0 36
  let ink ← random 0 2
  match ← random 0 (if depth == 0 then 9 else 12) with
  | 4 | 5 =>
    let width ← random 0 2
    return .mark (← random 0 5) left top (← random 1 3) ink ((← random 0 3) != 0) (if width == 0 then none else some width)
  | 0 => return .box left top (← random 1 12) (← random 1 8) ink
  | 1 => return .lines left top (← random 0 12) (← random 0 8) ink
  | 2 => return .picture (← random 0 2) left top (← random 1 8)
  | 3 => return .stranger left top
  | 10 | 11 => return .clipped left top (← random 1 20) (← random 1 20) (← items)
  | 12 =>
    let mask ← items
    return .group ((← random 0 1) == 0) (← items) (if (← random 0 1) == 0 then none else some mask)
  | _ => return .letter (← random 0 5) left top (← random 1 3) ink
where
  items : Check (List Item) := do (List.range (← random 0 4)).mapM fun _ => randomItem (depth - 1)

private partial def Item.lower (by_ : Nat) : Item → Item
  | .letter shape left base size ink => .letter shape left (base + by_) size ink
  | .mark shape left base size ink isFilled width => .mark shape left (base + by_) size ink isFilled width
  | .box left top width height ink => .box left (top + by_) width height ink
  | .lines left top width height ink => .lines left (top + by_) width height ink
  | .picture number left top size => .picture number left (top + by_) size
  | .stranger left base => .stranger left (base + by_)
  | .clipped left top width height items => .clipped left (top + by_) width height (items.map (lower by_))
  | .group isFaint items mask => .group isFaint (items.map (lower by_)) (mask.map (·.map (lower by_)))

/-- What someone may do to a page: something comes, goes, or changes, or all that follows moves down. -/
private partial def edited (items : List Item) : Check (List Item) := do
  let place ← random 0 items.length
  let (before, after) := (items.take place, items.drop place)
  match ← random 0 6, after with
  | 0, _ :: after => return before ++ after
  | 1, _ => return before ++ after.map (.lower 2)
  | 2, .clipped left top width height inner :: after => return before ++ .clipped left top width height (← edited inner) :: after
  | 2, .group isFaint inner mask :: after => return before ++ .group isFaint (← edited inner) mask :: after
  | 3, .group isFaint inner (some mask) :: after => return before ++ .group isFaint inner (some (← edited mask)) :: after
  | 3, one :: other :: after => return before ++ other :: one :: after
  | 4, _ :: after => return before ++ (← randomItem) :: after
  | 5, .clipped left top width height inner :: after => return before ++ .clipped (left + 2) top width height inner :: after
  | 5, .group isFaint inner mask :: after => return before ++ .group (!isFaint) inner mask :: after
  | _, _ => return before ++ (← randomItem) :: after

/-- The glyphs and images have their numbers in the order in which they come, as in every drawing. The images are large if they have to be
unpacked. -/
private partial def drawingOf (items : List Item) (isPacked : Bool := false) : Pdf.Drawing :=
  items.foldl (init := { width := 30, height := 40 }) add
where
  color (number : Nat) : Pdf.Color := { red := number.toFloat / 2, green := 1 }
  ink (number : Nat) : Pdf.Paint := .solid (color number)
  outline (drawing : Pdf.Drawing) (shape : Nat) : Nat × Pdf.Drawing :=
    let glyph : Pdf.Glyph := { outline := square 0 0 (1 + shape % 3) (1 + shape / 3) |>.transform { f := -1 } }
    match drawing.glyphs.findIdx? (·.name == glyph.name) with
    | some index => (index, drawing)
    | none => (drawing.glyphs.size, { drawing with glyphs := drawing.glyphs.push glyph })
  square (left top width height : Nat) : Pdf.Path :=
    ({ left := left.toFloat, low := top.toFloat, right := (left + width).toFloat, high := (top + height).toFloat } : Pdf.Rectangle).path
  emit (drawing : Pdf.Drawing) (command : Pdf.Command) : Pdf.Drawing := { drawing with commands := drawing.commands.push command }
  add (drawing : Pdf.Drawing) : Item → Pdf.Drawing
    | .letter shape left base size number =>
      let (index, drawing) := outline drawing shape
      emit drawing (.glyph index { a := size.toFloat, d := -size.toFloat, e := left.toFloat, f := base.toFloat } (ink number))
    | .mark shape left base size number isFilled width =>
      let (index, drawing) := outline drawing shape
      emit drawing (.stamp index { a := size.toFloat, d := size.toFloat, e := left.toFloat, f := base.toFloat }
        (if isFilled then some (.nonzero, color number) else none)
        (width.map fun width => ({ width := 2 * width.toFloat, miterLimit := 1 }, color (2 - number))))
    | .box left top width height color => emit drawing (.fill (square left top width height) .nonzero (ink color))
    | .lines left top width height color => emit drawing (.stroke (square left top width height) { width := 2, miterLimit := 1 } (ink color))
    | .picture number left top size =>
      let pixels : ByteArray := .mk #[number.toUInt8, 0, 0, 255]
      let image : Pdf.Image := if isPacked then
          { width := 64, height := 64, data := .packed { (default : Pdf.Packed) with data := pixels }, name := number.toUInt64 }
        else { width := 1, height := 1, data := .rgba pixels, name := number.toUInt64 }
      let (index, drawing) := match drawing.images.findIdx? (·.name == image.name) with
        | some index => (index, drawing)
        | none => (drawing.images.size, { drawing with images := drawing.images.push image })
      emit drawing (.image index { a := size.toFloat, d := size.toFloat, e := left.toFloat, f := top.toFloat } 1)
    | .stranger left base =>
      emit drawing (.text { text := "a", width := 1, place := { a := 4, d := -4, e := left.toFloat, f := base.toFloat } } { name := "Other" } (ink 0))
    | .clipped left top width height items =>
      emit (items.foldl add (emit (emit drawing .save) (.clip (square left top width height) .nonzero))) .restore
    | .group isFaint items mask =>
      let drawing := items.foldl add (emit drawing (.beginGroup (if isFaint then 0.5 else 1) .multiply))
      emit (mask.elim drawing fun mask => mask.foldl add (emit drawing (.beginMask .luminosity))) .endGroup

def repaintingTests : Check Unit := do
  let show_ (painter : Painter) (desk : Desk) (items : List Item) : Painter × Desk × Array Draw :=
    let drawing := drawingOf items
    let (painter, load) := painter.load drawing
    let picture : Picture := { viewer := "viewer", edition := 0, page := 0, width := 60, height := 80 }
    let (painter, commands) := painter.show_ 7 picture drawing
    let steps : Array Draw := commands.flatMap fun
      | .draw _ steps => steps
      | _ => #[]
    (painter, (load ++ commands).foldl Desk.follow desk, steps)
  let mut parts := 0
  for round in [0:400] do
    let mut items ← (List.range (← random 0 (1 + round / 16))).mapM fun _ => randomItem
    let mut (painter, desk, _) := show_ {} {} items
    for change in [0:4] do
      let before := items
      items ← edited items
      let (painter', desk', steps) := show_ painter desk items
      let (_, anew, all) := show_ {} {} items
      check s!"a page of which a part is painted again looks right {round}.{change}" (desk'.cells == anew.cells) fun _ =>
        s!"{(desk'.cells.zip anew.cells).countP fun (cell, other) => cell != other} cells differ, {steps.size} steps in place of {all.size}\n\
          before: {repr before}\nafter: {repr items}"
      let (_, again) := painter'.restore 7
      check s!"and after its canvas was lost {round}.{change}" ((again.foldl Desk.follow { desk' with papers := [blankPaper 0 0] }).cells == anew.cells)
      unless steps[0]? matches some (Draw.resize ..) do parts := parts + 1
      (painter, desk) := (painter', desk')
  check "most of the time that is only a part" (parts > 1200) fun _ => s!"{parts} of 1600"

/-- A page on which large images arrive while it changes looks in the end as if nothing had ever changed. -/
def arrivingTests : Check Unit := do
  let tell (painter : Painter) (desk : Desk) (change : Painter → Painter × Array Command) : Painter × Desk :=
    let (painter, commands) := change painter
    (painter, commands.foldl Desk.follow desk)
  let show_ (painter : Painter) (desk : Desk) (items : List Item) (scale : Nat) : Painter × Desk :=
    let drawing := drawingOf items (isPacked := true)
    let (painter, desk) := tell painter desk (·.load drawing)
    let picture : Picture := { viewer := "viewer", edition := 0, page := 0, width := 30 * scale, height := 40 * scale }
    let (painter, desk) := tell painter desk (·.show_ 7 picture drawing)
    let (painter, desk) := tell painter desk (·.trim [("viewer", .ofList [(0, drawing)])])
    tell painter desk (·.unpackNext (.pure [("viewer", 0)]))
  let arrive (painter : Painter) (desk : Desk) : Painter × Desk :=
    match painter.unpacking with
    | none => (painter, desk)
    | some id =>
      let (painter, desk) := tell painter desk (·.arrive id 1 1)
      tell painter desk (·.unpackNext (.pure [("viewer", 0)]))
  let rest (painter : Painter) (desk : Desk) : Painter × Desk := (List.range 20).foldl (fun (painter, desk) _ => arrive painter desk) (painter, desk)
  for round in [0:300] do
    let mut items ← (List.range (← random 0 12)).mapM fun _ => randomItem
    let mut scale := 2
    let mut (painter, desk) := show_ {} {} items scale
    for _ in [0:← random 1 12] do
      match ← random 0 3 with
      | 0 => items ← edited items
      | 1 => scale ← random 1 3
      | _ =>
        (painter, desk) := arrive painter desk
        continue
      (painter, desk) := show_ painter desk items scale
    let (painter', desk') := rest painter desk
    let (fresh, anew) := show_ {} {} items scale
    let (_, anew) := rest fresh anew
    check s!"a page looks the same in the end, whenever its images have come {round}" (desk'.cells == anew.cells) fun _ =>
      s!"{(desk'.cells.zip anew.cells).countP fun (cell, other) => cell != other} cells differ\n{repr items}"
    check s!"no image is asked for in vain {round}" painter'.unpacking.isNone

end WebTests

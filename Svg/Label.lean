import Svg.Html

/-!
# Drawing labels

Draws the boxes that come of a label in HTML.
-/

namespace Svg

open Pdf (Rectangle Color)
open Xml (Element)

/-- The element of SVG that draws a picture of a label at its place. In HTML, a picture fills its box. -/
private def placed (element : Element) (x y width height : Float) : Element :=
  let own := element.attributes.filter fun (name, _) => !["x", "y", "width", "height"].contains name
  let place := #[("x", toString x), ("y", toString y), ("width", toString width), ("height", toString height)]
  if element.name == "svg" then { element with attributes := place ++ own }
  else
    let look := #[("href", element.value "src"), ("preserveAspectRatio", "none"), ("opacity", element.value "opacity")]
    { name := "image", attributes := place ++ look }

/-- The areas behind letters that have been set in a row, and the lines under them and through them, each with its colour. Browsers
put them on whole pixels, and don't ask the font where to draw lines. -/
private def marksOf (style : Style) (run : Run) : DrawM (Array (Rectangle × Color) × Array (Rectangle × Color)) := do
  let { ascent, descent, .. } ← measuresFor style
  let { a, e, f, .. } := run.place
  let bar (top height : Float) (color : Color) : Rectangle × Color :=
    ({ left := e, low := f + top, right := e + a * run.length, high := f + top + height }, color)
  let thickness := max 1 (style.fontSize / 10)
  let color := Html.faded style style.color
  return (style.background?.elim #[] fun color => #[bar (-ascent) (ascent + descent) color],
    (if style.isUnderlined then #[bar (max 1 (thickness / 2).ceil) thickness.floor color] else #[]) ++
      if style.isStruck then #[bar (-(ascent / 3 + thickness / 2)).round thickness.floor color] else #[])

/-- Draws pieces of a label, the letters over everything else. -/
private def drawPieces (draw : Draw) (styles : Array Style) (pieces : Array Piece) : DrawM (Array Item) := do
  let scope ← read
  let area (x y : Float) (area : Rectangle) (color : Color) : Item :=
    .shape (area.path.transform (.translate x y * scope.matrix)) .nonzero (some (.solid color)) none
  let mut items := #[]
  let mut runs := #[]
  let mut lines := #[]
  let mut rows := #[]
  for { x, y, shown, .. } in pieces do
    match shown with
    | .area width height color => items := items.push (area x y { left := 0, low := 0, right := width, high := height } color)
    | .picture element width height => items := items ++ (← draw (placed element x y width height))
    | .letters letters width anchor between? hold =>
      /- Browsers put lines on whole pixels. -/
      let y := y.round
      let (own, stop) ← setRow styles letters 0
      for run in own do
        let (behind, across) ← marksOf (styles.getD run.style {}) run
        items := items ++ behind.map fun (place, color) => area x y place color
        lines := lines ++ across.map fun (place, color) => area x y place color
      runs := runs ++ own.map fun run => { run with place := run.place * .translate x y }
      let point := match anchor with | .start => x | .middle => x + width / 2 | .end_ => x + width
      let letters := letters.filter fun letter => letter.char == ' ' || letter.isSeen styles
      if letters.any (·.char != ' ') then rows := rows.push { letters, x := point, y, stop := x + stop, anchor, between?, hold }
  let texts := lines ++ (← showRuns draw (styles.map ({ · with isUnderlined := false, isStruck := false })) runs)
  if texts.isEmpty then return items
  return items.push (.text (← labelsOf styles rows) texts)

/-- Draws the HTML in an element. -/
def drawLabel (draw : Draw) (element : Element) (x y : Float) : DrawM (Array Item) := do
  let { laid, styles, scale } ← Html.layOut element
  let groups := laid.pieces.foldl (init := #[]) fun (groups : Array (Array Piece)) piece =>
    match groups.back? with
    | some last => if last[0]?.any (·.window? == piece.window?) then groups.pop.push (last.push piece) else groups.push #[piece]
    | none => #[#[piece]]
  withReader (fun scope => { scope with matrix := .scale scale scale * .translate x y * scope.matrix }) do
    let { matrix, .. } ← read
    groups.flatMapM fun pieces => do
      let items ← drawPieces draw styles pieces
      return match pieces[0]?.bind (·.window?) with
        | some window =>
          if window.width ≤ 0 || window.height ≤ 0 then #[] else #[.clipped (window.path.transform matrix) .nonzero items]
        | none => items

end Svg

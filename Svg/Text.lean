import Svg.Row
import Svg.Trail

/-!
# Texts

The letters of a text go one after the other, along a path, or where attributes put them.
-/

namespace Svg

open Xml (Element)

/-! ## Reading -/

private structure Reading where
  styles : Array Style := #[]
  letters : Array Letter := #[]
  /-- The paths that letters go along. -/
  trails : Array Trail := #[]
  /-- Whether more white space would mean nothing. -/
  isAfterSpace : Bool := true

private def Reading.add (style : Nat) (keepsSpaces : Bool) (rise : Float) (text : String) (reading : Reading) : Reading :=
  text.foldl (init := reading) fun reading char =>
    let isSpace := char == ' ' || char == '\n' || char == '\t' || char == '\r'
    if isSpace && !keepsSpaces && reading.isAfterSpace then reading
    else { reading with
      letters := reading.letters.push { char := if isSpace then ' ' else char, style, rise }
      isAfterSpace := isSpace }

/-- How far `baseline-shift` lifts letters. -/
private def riseOf (value : String) (fontSize : Float) : Float :=
  match value with
  | "super" => 0.4 * fontSize
  | "sub" => -0.2 * fontSize
  | _ => (read? length value).elim 0 (·.units fontSize fontSize)

/-- Reads an element whose style is already in the scope. -/
private partial def Reading.element (scope : Scope) (rise : Float) (element : Element) (before : Reading) : Reading :=
  if element.value "display" == "none" then before
  else
    let { style, .. } := scope
    let number := before.styles.size
    let first := before.letters.size
    let add := Reading.add number (style.spaces != .joined) rise
    let reading := add element.text { before with styles := before.styles.push style }
    let reading := element.children.foldl (init := reading) fun reading child =>
      let reading := if !["tspan", "a", "textPath"].contains child.name then reading else
        let rise := rise + riseOf (child.value "baseline-shift") style.fontSize
        reading.element { scope with style := style.within child scope.viewport } rise child
      add child.tail reading
    let list (name : String) (axis : Axis) : Array Float :=
      ((element.value? name).bind (read? lengths)).elim #[] (·.map (·.units style.fontSize (scope.whole axis)))
    let (xs, ys, dxs, dys) := (list "x" .across, list "y" .down, list "dx" .across, list "dy" .down)
    let turns := ((element.value? "rotate").bind (read? numbers)).getD #[]
    let length? := (scope.length? element "textLength" .across).map (·, element.value "lengthAdjust" == "spacingAndGlyphs")
    let trail? := if element.name == "textPath" then some reading.trails.size else none
    let reading := if trail?.isNone then reading else { reading with trails := reading.trails.push (trailOf scope element) }
    if xs.isEmpty && ys.isEmpty && dxs.isEmpty && dys.isEmpty && turns.isEmpty && length?.isNone && trail?.isNone then reading
    else
      (reading.letters.size - first).fold (init := reading) fun index _ reading =>
        { reading with letters := reading.letters.modify (first + index) fun letter =>
            let trail? := letter.trail?.or trail?
            { letter with
              /- Along a path, only one of the two says where. -/
              x? := letter.x?.or xs[index]?, y? := if trail?.isSome then none else letter.y?.or ys[index]?
              dx? := letter.dx?.or dxs[index]?, dy? := letter.dy?.or dys[index]?
              turn? := letter.turn?.or (turns[index]?.or turns.back?), length? := letter.length?.or length?, trail? } }

/-- Parts letters where a path begins or ends, and wherever an attribute gives one a place of its own. White space at the end of a
line means nothing. -/
private def chunks (reading : Reading) : Array (Array Letter) :=
  let parts := reading.letters.foldl (init := #[]) fun (chunks : Array (Array Letter)) letter =>
    let goesOn := (chunks.back?.bind (·[0]?)).any (·.trail? == letter.trail?)
    if goesOn && letter.x?.isNone && letter.y?.isNone then chunks.modify (chunks.size - 1) (·.push letter)
    else chunks.push #[letter]
  let isLoose (letter : Letter) : Bool := letter.char == ' ' && (reading.styles.getD letter.style {}).spaces == .joined
  parts.map fun letters => if letters.back?.any isLoose then letters.pop else letters

/-! ## Setting -/

/-- Sets letters around a point, or around one of a path. Those that are not on the path are left out. -/
private def setChunk (styles : Array Style) (letters : Array Letter) (trail? : Option Trail) (x y : Float) :
    DrawM (Array Run × Float) := do
  let some first := letters[0]? | return (#[], x)
  let (runs, width) ← setRow styles letters 0
  let (runs, width, stretch, more) ← match first.length? with
    | some (length, true) => pure (runs, length, if width > 0 then length / width else 1, 0)
    | some (length, false) => do
      let more := (length - width) / (letters.size - 1).toFloat
      let (runs, _) ← setRow styles letters more
      pure (runs, length, 1, more)
    | none => pure (runs, width, 1, 0)
  let start := match (styles.getD first.style {}).anchor with
    | .start => x
    | .middle => x - width / 2
    | .end_ => x - width
  let runs := runs.map fun run => { run with place := run.place * .scale stretch 1 * .translate start y }
  let some trail := trail? | return (runs, start + width)
  let onTrail := runs.filterMap fun run => do
    let own := run.length * (styles.getD run.style {}).fontSize * stretch - more
    return { run with place := run.place * (← trail.onto? (run.place.e + own / 2)) }
  return (onTrail, start + width)

/-! ## Drawing -/

/-- Sets a text, and says where its rows are. -/
private def setText (reading : Reading) : DrawM (Array Run × Array Row) := do
  let { styles, trails, .. } := reading
  let mut runs := #[]
  let mut rows := #[]
  let mut (x, y) := (0.0, 0.0)
  let mut last? : Option Nat := none
  for letters in chunks reading do
    let some first := letters[0]? | continue
    let isSeen := letters.any (·.isSeen styles)
    let trail? := first.trail?.bind (trails[·]?)
    if first.trail? != last? then
      /- On each path a text begins anew, and after the last one it goes on where that ends. -/
      (x, y) := if trail?.isSome then (0, 0) else (last?.bind (trails[·]?)).elim (0, 0) (·.stop)
      last? := first.trail?
    if let some { name, curves := #[], .. } := trail? then
      if isSeen then remark s!"a text along a path is left out, because there is no path {name}".trimAsciiEnd.copy
    /- What moves the first letter moves all of them, also if they are on both sides of the point or before it. -/
    x := first.x?.getD x + first.dx?.getD 0
    y := first.y?.getD y + first.dy?.getD 0
    let letters := letters.set! 0 { first with dx? := none, dy? := none }
    let (set, stop) ← setChunk styles letters trail? x y
    runs := runs ++ set
    if isSeen then rows := rows.push { letters, x, y, stop, anchor := (styles.getD first.style {}).anchor }
    y := y + (letters.filterMap (·.dy?)).foldl (· + ·) 0
    x := stop
  return (runs, rows)

/-- Draws a text. LaTeX can't set one along a path, so that stays in the picture. -/
def drawText (draw : Draw) (element : Element) : DrawM (Array Item) := do
  let scope ← read
  let reading := ({} : Reading).element scope 0 element
  let hasTrail := reading.trails.any (!·.curves.isEmpty)
  if scope.forLatex && hasTrail then remark "text along a path keeps the font of the drawing" (isWarning := false)
  withReader ({ · with forLatex := scope.forLatex && !hasTrail }) do
    let (runs, rows) ← setText reading
    let items ← showRuns draw reading.styles runs
    if items.isEmpty || scope.isStencil || hasTrail then return items
    return #[.text (← labelsOf reading.styles rows) items]

end Svg

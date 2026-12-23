import Dvips.Special
import Pdf.Embed
import Std.Data.HashMap

/-!
# Lines and curves without PostScript

The commands of `tpic` collect points until one of them draws, and those of emTeX draw from one place on the page to another.
-/

namespace Dvips

open Tex (Scaled)

/-- How many pixels an inch has. TeX Live takes as many for a file that becomes a PDF. -/
def resolution : Nat := 8000

/-- The scaled points in a hundred inches. -/
private def hundredInches : Int := 7227 * 65536

/-- A length in pixels. -/
def pixels (length : Scaled) : Int := (200 * length * resolution + hundredInches) / (2 * hundredInches)

/-- A place in pixels, measured from where TeX begins a page, downwards. -/
abbrev Point := Float × Float

/-- What the commands so far have left. -/
structure Drawing where
  /-- How wide the lines of `tpic` are, in inches. -/
  width : Float := 0.005
  /-- In inches, from the place of the command that will draw it. -/
  path : Array Point := #[]
  /-- Whether the next command fills what it surrounds, and how. Without a number, it takes the colour of the text. -/
  shade? : Option (Option Float) := none
  /-- How `sh` without a number has things filled. -/
  texture : Float := 0.5
  /-- How wide the lines of emTeX are, in pixels. -/
  emWidth : Float := (pixels 26214).toFloat
  emPlace : Point := (0, 0)
  emPoints : Std.HashMap Nat Point := {}

namespace Drawing

private def real (value : Float) : String := Pdf.Syntax.latin1 (Pdf.Serialize.decimal (.ofFloat value 3) .empty)

private def place : Point → String
  | (x, y) => s!"{real x} {real y} "

private def middle (a b : Point) : Point := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)

private def distance (a b : Point) : Float := ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2).sqrt

/-- PostScript for a path through points. -/
private def lines (path : Array Point) : String :=
  String.join (path.toList.zipIdx.map fun (point, index) => place point ++ if index == 0 then "moveto " else "lineto ")

/-- PostScript for a smooth curve from the first to the last of some points. It goes through the middle between any two others. -/
private def curve (path : Array Point) : String :=
  if path.size < 3 then lines path
  else
    let point (index : Nat) : Point := path.getD index (0, 0)
    let toward (from_ to : Point) : Point := (from_.1 + (to.1 - from_.1) * 2 / 3, from_.2 + (to.2 - from_.2) * 2 / 3)
    let bend (index : Nat) : String :=
      let (start, guide, stop) := (middle (point index) (point (index + 1)), point (index + 1), middle (point (index + 1)) (point (index + 2)))
      place (toward start guide) ++ place (toward stop guide) ++ place stop ++ "curveto "
    lines #[point 0, middle (point 0) (point 1)] ++ String.join ((List.range (path.size - 2)).map bend) ++
      place (point (path.size - 1)) ++ "lineto "

/-- The pattern for a line of a length, which begins and ends with a dash or a dot. -/
private def pattern (width length : Float) : Stroke → String
  | .solid | .hidden => ""
  | .dashed dash =>
    let pieces := length / dash
    let count := if pieces < 2.5 then max 1 pieces.round else 2 * (pieces / 2).floor + 1
    s!"[{real (length / count)}] 0 setdash "
  | .dotted gap =>
    let period := (length - width) / max 1 ((length - width) / gap).round
    s!"[{real width} {real (max 1 (period - width))}] 0 setdash "

/-- PostScript that fills a path and draws it with lines of a width. The colour stays as it was before. -/
private def paint (shade? : Option (Option Float)) (width : Float) (path : String) (outlines : List String) : String :=
  let fill := shade?.elim "" fun gray? => s!"gsave {gray?.elim "" (s!"{real ·} setgray ")}newpath {path}fill grestore "
  let draw := if outlines.isEmpty then "" else
    s!"gsave {real width} setlinewidth 1 setlinecap {String.join (outlines.map (s!"newpath {·}stroke "))}grestore "
  s!"{fill}{draw}\n"

/-- Carries out a command of `tpic` at a place, and returns PostScript for it. `inch` is how many pixels an inch of its lengths has. -/
def tpic (drawing : Drawing) (command : Tpic) (origin : Point) (inch : Float) : Drawing × String :=
  let done := { drawing with path := #[], shade? := none }
  let there : Point → Point | (x, y) => (origin.1 + x * inch, origin.2 + y * inch)
  let path := drawing.path.map there
  let width := drawing.width * inch
  let inPixels : Stroke → Stroke
    | .dashed dash => .dashed (dash * inch)
    | .dotted gap => .dotted (gap * inch)
    | stroke => stroke
  match command with
  | .width width => ({ drawing with width }, "")
  | .point x y => ({ drawing with path := drawing.path.push (x, y) }, "")
  | .shade gray? => ({ drawing with shade? := some (gray?.getD drawing.texture) }, "")
  /- In TeX Live, only a `sh` after it makes the texture show. -/
  | .texture gray => ({ drawing with shade? := some none, texture := gray }, "")
  | .path stroke =>
    let isClosed := path.size > 2 && path[0]?.any (some · == path.back?)
    let whole := lines (if isClosed then path.pop else path) ++ if isClosed then "closepath " else ""
    /- Each line has a pattern of its own, so that corners always show. -/
    let sides := (path.toList.zip (path.toList.drop 1)).map fun (a, b) => pattern width (distance a b) (inPixels stroke) ++ lines #[a, b]
    let outlines := match stroke with
      | .hidden => []
      | .solid => [whole]
      | _ => sides
    (done, if path.size < 2 then "" else paint drawing.shade? width whole outlines)
  | .spline stroke =>
    let dashes := match inPixels stroke with
      | .dashed dash => pattern width dash (.dashed dash)
      | .dotted gap => pattern width (gap + width) (.dotted gap)
      | _ => ""
    (done, if path.size < 2 then "" else paint none width "" [dashes ++ curve path])
  | .arc x y across down start stop stroke =>
    let degrees (angle : Float) : Float := angle * 180 / 3.141592653589793
    let whole := place (there (x, y)) ++ place (across * inch, down * inch) ++ place (degrees start, degrees stop) ++ "ellipse "
    (done, paint drawing.shade? width whole (if stroke matches .hidden then [] else [whole]))

/-- Carries out a command of emTeX at a place, and returns PostScript for it. -/
def em (drawing : Drawing) (command : Em) (origin : Point) : Drawing × String :=
  let line (first last : Point) (width : Float) : String :=
    s!"gsave {real width} setlinewidth 1 setlinecap newpath {lines #[first, last]}stroke grestore\n"
  match command with
  | .width width => ({ drawing with emWidth := (pixels width).toFloat }, "")
  | .moveTo => ({ drawing with emPlace := origin }, "")
  | .lineTo => ({ drawing with emPlace := origin }, line drawing.emPlace origin drawing.emWidth)
  | .point number => ({ drawing with emPoints := drawing.emPoints.insert number origin }, "")
  | .line first last width? => (drawing, match drawing.emPoints[first]?, drawing.emPoints[last]? with
    | some first, some last => line first last (width?.elim drawing.emWidth fun width => (pixels width).toFloat)
    | _, _ => "")

end Drawing

end Dvips

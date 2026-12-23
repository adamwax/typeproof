import Svg.Scene
import Svg.Values
import Xml

/-!
# Styles

What elements hand down to those in them: colours, pens and fonts.
-/

namespace Svg

open Pdf (Color FillRule Pen)
open Xml (Element)

/-- What an area or a line is painted with, as an element says it. -/
inductive Ink where
  | none
  | color (color : Color)
  /-- The colour of the text around it. -/
  | current
  /-- The gradient or the pattern with this name, or else a colour. -/
  | named (name : String) (otherwise? : Option Color)
  /-- What the line has that a marker is on, for its own area or for itself. -/
  | context (isLine : Bool)
deriving BEq, Inhabited, Repr

/-- The line of a text that `y` stands for. -/
inductive Baseline where
  | alphabetic
  /-- Half as high as a small letter. -/
  | middle
  /-- In the middle between the top and the bottom of the font. -/
  | central
  /-- A little below the top, where the letters of some scripts hang. -/
  | hanging
  | top
  | bottom
deriving BEq, Inhabited, Repr

/-- What becomes of white space. -/
inductive Spaces where
  /-- Several spaces count as one, and those at the end of a line don't count at all. -/
  | joined
  /-- They count, but not at the end of a line. -/
  | hanging
  | kept
deriving BEq, Inhabited

/-- How high the lines of a label are. -/
inductive Leading where
  /-- As the font wants it. -/
  | normal
  | times (sizes : Float)
  | fixed (height : Float)
deriving Inhabited

structure Style where
  color : Color := {}
  /-- Missing as long as nobody has said it, which means black. -/
  fill? : Option Ink := none
  fillOpacity : Float := 1
  fillRule : FillRule := .nonzero
  clipRule : FillRule := .nonzero
  stroke : Ink := .none
  strokeOpacity : Float := 1
  pen : Pen := { miterLimit := 4 }
  /-- Whether the area is painted over the line. -/
  isFillLast : Bool := false
  isVisible : Bool := true
  /-- The markers at the start of a line, at its corners, and at its end. -/
  markers : Vector (Option String) 3 := .replicate 3 none
  families : List String := []
  fontSize : Float := 12
  weight : Nat := 400
  isItalic : Bool := false
  isSlanted : Bool := false
  letterSpacing : Float := 0
  wordSpacing : Float := 0
  anchor : Anchor := .start
  baseline : Baseline := .alphabetic
  isUnderlined : Bool := false
  isStruck : Bool := false
  spaces : Spaces := .joined
  /- The rest is only for labels in HTML. -/
  /-- What is behind the letters. -/
  background? : Option Color := none
  /-- Where the lines start or end. -/
  align : Anchor := .start
  leading : Leading := .normal
  /-- Whether lines of the file are lines of the text, too. -/
  keepsLines : Bool := false
  wraps : Bool := true
  /-- Whether a word is parted that is too long for a line. -/
  partsWords : Bool := false
deriving Inhabited

/-- The name in `url(#name)`, and what follows it. -/
def reference? (value : String) : Option (String × String) := do
  let rest ← value.trimAscii.dropPrefix? "url("
  let (name, after) ← match rest.toString.splitOn ")" with
    | name :: after => some (name, ")".intercalate after)
    | [] => none
  return ((withoutMarks name).dropWhile (· == '#') |>.toString, after.trimAscii.toString)

private def ink? (value : String) : Option Ink :=
  match reference? value with
  | some (name, after) => some (.named name (color? after))
  | none => match value with
    | "none" => some .none
    | "currentColor" | "currentcolor" => some .current
    | "context-fill" => some (.context false)
    | "context-stroke" => some (.context true)
    | _ => (color? value).map .color

/-- Reads a part of a whole, such as an opacity. -/
def share? (value : String) : Option Float :=
  (read? length value).map fun length => max 0 (min 1 (length.units 0 1))

/-- Reads the size of a font. The names mean what they do in Inkscape, where everything is smaller than in a browser. -/
private def fontSize? (value : String) (outer : Float) : Option Float :=
  match value with
  | "xx-small" => some 6
  | "x-small" => some 8
  | "small" => some 10
  | "medium" => some 12
  | "large" => some 14
  | "x-large" => some 18
  | "xx-large" => some 24
  | "smaller" => some (outer / 1.2)
  | "larger" => some (outer * 1.2)
  | _ => (read? length value).map (·.units outer outer)

private def weight? (value : String) (outer : Nat) : Option Nat :=
  match value with
  | "normal" => some 400
  | "bold" => some 700
  | "bolder" => some (if outer < 400 then 400 else if outer < 600 then 700 else 900)
  | "lighter" => some (if outer < 600 then 100 else if outer < 800 then 400 else 700)
  | _ => (read? number value).map (·.toUInt64.toNat)

private def ruleOf (value : String) : FillRule := if value == "evenodd" then .evenOdd else .nonzero

/-- The lengths of dashes and gaps. Without any, or if all are 0, the line is whole. -/
private def dash (value : String) (units : Length → Float) : Array Float :=
  let lengths := ((read? lengths value).getD #[]).map units
  if lengths.all (· == 0) || lengths.any (· < 0) then #[] else lengths

private def baseline? : String → Option Baseline
  | "auto" | "baseline" | "alphabetic" | "no-change" | "use-script" | "ideographic" => some .alphabetic
  | "middle" => some .middle
  | "central" => some .central
  | "hanging" => some .hanging
  | "text-before-edge" | "before-edge" | "text-top" | "top" => some .top
  | "text-after-edge" | "after-edge" | "text-bottom" | "bottom" => some .bottom
  | _ => none

private def side? : String → Option Anchor
  | "left" | "start" | "justify" => some .start
  | "center" | "middle" => some .middle
  | "right" | "end" => some .end_
  | _ => none

/-- How far apart the corners of a page are, divided by √2. That is what a percentage means if it has no direction. -/
def diagonal (viewport : Float × Float) : Float :=
  ((viewport.1 * viewport.1 + viewport.2 * viewport.2) / 2).sqrt

/-- The style in an element, given the one around it. -/
def Style.within (outer : Style) (element : Element) (viewport : Float × Float) : Style :=
  let fontSize := (do fontSize? (← element.value? "font-size") outer.fontSize).getD outer.fontSize
  let units (length : Length) : Float := length.units fontSize (diagonal viewport)
  let units? (value : String) : Option Float := (read? length value).map units
  element.attributes.foldl (init := { outer with fontSize }) fun style (name, value) =>
    let withPen (change : Pen → Pen) : Style := { style with pen := change style.pen }
    let changed? : Option Style := do
      guard (value != "inherit")
      match name with
      | "color" => return { style with color := ← color? value }
      | "fill" => return { style with fill? := some (← ink? value) }
      | "fill-opacity" => return { style with fillOpacity := ← share? value }
      | "fill-rule" => return { style with fillRule := ruleOf value }
      | "clip-rule" => return { style with clipRule := ruleOf value }
      | "stroke" => return { style with stroke := ← ink? value }
      | "stroke-opacity" => return { style with strokeOpacity := ← share? value }
      | "stroke-width" =>
        let width ← units? value
        return withPen ({ · with width })
      | "stroke-linecap" =>
        return withPen ({ · with cap := match value with | "round" => .round | "square" => .square | _ => .butt })
      | "stroke-linejoin" =>
        return withPen ({ · with join := match value with | "round" => .round | "bevel" => .bevel | _ => .miter })
      | "stroke-miterlimit" =>
        let miterLimit ← read? number value
        return withPen ({ · with miterLimit })
      | "stroke-dasharray" => return withPen ({ · with dash := dash value units })
      | "stroke-dashoffset" =>
        let dashPhase ← units? value
        return withPen ({ · with dashPhase })
      | "paint-order" => return { style with isFillLast := value.startsWith "stroke" }
      | "visibility" => return { style with isVisible := value == "visible" }
      | "marker-start" => return { style with markers := style.markers.set 0 ((reference? value).map (·.1)) }
      | "marker-mid" => return { style with markers := style.markers.set 1 ((reference? value).map (·.1)) }
      | "marker-end" => return { style with markers := style.markers.set 2 ((reference? value).map (·.1)) }
      | "font-family" => return { style with families := (value.splitOn ",").map withoutMarks }
      | "font-weight" => return { style with weight := ← weight? value outer.weight }
      | "font-style" => return { style with isItalic := value == "italic", isSlanted := value.startsWith "oblique" }
      | "letter-spacing" => return { style with letterSpacing := (units? value).getD 0 }
      | "word-spacing" => return { style with wordSpacing := (units? value).getD 0 }
      | "text-anchor" => return { style with anchor := match value with | "middle" => .middle | "end" => .end_ | _ => .start }
      | "text-decoration" | "text-decoration-line" =>
        let has (word : String) : Bool := (value.splitOn word).length > 1
        return { style with isUnderlined := has "underline", isStruck := has "line-through" }
      | "dominant-baseline" | "alignment-baseline" => return { style with baseline := ← baseline? value }
      | "space" => return { style with spaces := if value == "preserve" then .kept else .joined }
      | "white-space" =>
        let spaces := match value with
          | "pre" | "break-spaces" => .kept
          | "pre-wrap" => .hanging
          | _ => .joined
        let keepsLines := spaces != .joined || value == "pre-line"
        return { style with spaces, keepsLines, wraps := value != "nowrap" && value != "pre" }
      | "text-align" => return { style with align := ← side? value }
      | "line-height" => return { style with leading := match read? length value with
          | some { value, unit := "" } => .times value
          | some length => .fixed (length.units fontSize fontSize)
          | none => .normal }
      | "overflow-wrap" | "word-wrap" | "word-break" =>
        return { style with partsWords := ["break-word", "anywhere", "break-all"].contains value }
      | _ => none
    changed?.getD style

end Svg

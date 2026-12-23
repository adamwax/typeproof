import Font.OpenType.Open
import Font.OpenType.Subset
import Pdf.Embed
import Svg.Area
import Svg.Bitmap
import Svg.Style

/-!
# What drawing goes by

Where in a file an element is, what the elements around it say, and what the drawing has used so far.
-/

namespace Svg

open Pdf (Matrix Rectangle)
open Xml (Element)

/-- An element with those that it is in, the outermost last. -/
structure Named where
  element : Element
  around : List Element
deriving Inhabited

/-- A file with a drawing. -/
structure Source where
  /-- The elements that others can refer to. -/
  named : Std.HashMap String Named := {}
  /-- Its path in the project, which the names of images are relative to. -/
  path : String := ""
deriving Inhabited

/-- Finds the elements with a name. If several have the same, the first counts. -/
partial def Source.of (root : Element) (path : String) : Source :=
  { named := collect [] {} root, path }
where
  collect (around : List Element) (named : Std.HashMap String Named) (element : Element) : Std.HashMap String Named :=
    let named := (element.value? "id").elim named fun name => named.insertIfNew name { element, around }
    element.children.foldl (collect (element :: around)) named

structure Scope where
  source : Source
  style : Style := {}
  /-- Maps the space that lengths are in onto the page. -/
  matrix : Matrix
  /-- The size of the window that percentages are parts of. -/
  viewport : Float × Float
  /-- What the line has that a marker is on, for its area and for itself. -/
  context : Option Paint × Option Paint := (none, none)
  /-- The names of the elements that are being drawn because others refer to them. None can be a part of itself. -/
  users : List String := []
  /-- The paths of the files that are being drawn, each as an image in the next one. -/
  files : List String := []
  /-- Whether only the area counts that shapes cover, because something is cut to it. -/
  isStencil : Bool := false
  /-- Whether LaTeX sets the texts. -/
  forLatex : Bool := false
  /-- Whether it gets pictures of what a document may have no font for. -/
  hasParts : Bool := false
deriving Inhabited

/-- A font that texts are set in. -/
structure UsedFont where
  opened : Font.OpenType.OpenedFont
  /-- What its glyphs look like, for lines along their edges. -/
  outlines : Thunk Pdf.TrueType

def UsedFont.of (opened : Font.OpenType.OpenedFont) : UsedFont where
  opened
  outlines := .mk fun _ => opened.font.face.toTrueType

/-- What some letters look like, black, on a page of their own. A length of 10 is the size of their font. -/
structure Lettering where
  text : String
  /-- The numbers of their fonts. -/
  fonts : Array Nat
  items : Array Item
  area : Rectangle

structure State where
  library : Font.OpenType.Library
  /-- Reads a file by its path in the project, or by its name in TeX Live. -/
  read : String → IO (Option ByteArray)
  fonts : Array UsedFont := #[]
  /-- The fonts that have been looked for, by their names, or what to tell the author about one that isn't here. -/
  known : Std.HashMap String (Except String (Option Nat)) := {}
  images : Array Bitmap := #[]
  parts : Array Lettering := #[]
  /-- The characters that no font here has. A box stands for each. -/
  boxes : Array UInt32 := #[]
  /-- How many pixels a point of the page has, where something can only be shown in pixels. -/
  density : Float := 4
  /-- How many pixels all filters together can still work on. As it gets less, they get coarser. -/
  room : Nat := 20000000
  /-- What is not here, and what cannot be shown as the file says it. -/
  remarks : Array Pdf.Embed.Remark := #[]
  /-- How many elements can still be drawn. A small file can refer to its elements so often that they are millions. -/
  left : Nat := 2000000

abbrev DrawM := ReaderT Scope (StateT State IO)

/-- What draws an element with all that is in it. -/
abbrev Draw := Element → DrawM (Array Item)

/-- Tells the author about something in the file, in a sentence without its full stop. -/
def remark (text : String) (advice : String := "") (isWarning : Bool := true) : DrawM Unit := do
  let remark := { text, advice, isWarning, drawing := (← MonadReader.read).source.path }
  modify fun state => if state.remarks.contains remark then state else { state with remarks := state.remarks.push remark }

/-! ## Lengths -/

/-- The direction of a length, which says what a percentage is a part of. -/
inductive Axis where
  | across
  | down
  | both

namespace Scope

variable (scope : Scope)

def whole : Axis → Float
  | .across => scope.viewport.1
  | .down => scope.viewport.2
  | .both => diagonal scope.viewport

/-- The length that an attribute has. -/
def length? (element : Element) (name : String) (axis : Axis) : Option Float := do
  return (← read? length (← element.value? name)).units scope.style.fontSize (scope.whole axis)

def length (element : Element) (name : String) (axis : Axis) (otherwise : Float := 0) : Float :=
  (scope.length? element name axis).getD otherwise

/-- The scope for what is in an element that others refer to. It gets its style from those around it. -/
def inside (name : String) (named : Named) : Scope :=
  let style : Style := (named.element :: named.around).foldr (fun element style => style.within element scope.viewport) {}
  { scope with style, users := name :: scope.users }

end Scope

/-- The element with a name, unless it is being drawn already. -/
def find? (name : String) (kinds : List String) : DrawM (Option Named) := do
  let { source, users, .. } ← MonadReader.read
  return do
    let named ← source.named[name]?
    guard (kinds.contains named.element.name && !users.contains name)
    return named

/-- Reads the four numbers of a `viewBox`. -/
def viewBox? (element : Element) : Option Rectangle := do
  let #[x, y, width, height] ← read? numbers (← element.value? "viewBox") | none
  guard (width > 0 && height > 0)
  return { left := x, low := y, right := x + width, high := y + height }

/-- Fits a box into a window that has its corner at the origin, as `preserveAspectRatio` says. -/
def fit (box : Rectangle) (width height : Float) (aspect : String) : Matrix :=
  let across := width / box.width
  let down := height / box.height
  let (across, down) :=
    if aspect.startsWith "none" then (across, down)
    else
      let both := if (aspect.splitOn "slice").length > 1 then max across down else min across down
      (both, both)
  let part (side : String) : Float :=
    if (aspect.splitOn (side ++ "Min")).length > 1 then 0 else if (aspect.splitOn (side ++ "Max")).length > 1 then 1 else 0.5
  .translate (-box.left) (-box.low) * .scale across down
    * .translate ((width - box.width * across) * part "x") ((height - box.height * down) * part "Y")

/-- The rectangle around the areas of some items, without the lines along their edges, in the space that lengths are in. -/
def boxOf (items : Array Item) : DrawM (Option Rectangle) :=
  return (← MonadReader.read).matrix.inverse?.bind (Area.inside · items)

/-- Maps the unit square onto a rectangle. -/
def onto (box : Rectangle) : Matrix := .scale box.width box.height * .translate box.left box.low

/-- The area of a mask or a filter, in the space that lengths are in. `box` is around what it is for. Unless it says otherwise, it
reaches a bit further. -/
def Scope.frame (scope : Scope) (element : Element) (isOnPage : Bool) (box : Rectangle) : Rectangle :=
  let measure := if isOnPage then scope else { scope with viewport := (1, 1) }
  let side (name : String) (axis : Axis) (part : Float) : Float := measure.length element name axis (part * measure.whole axis)
  let (x, y) := (side "x" .across (-0.1), side "y" .down (-0.1))
  let frame : Rectangle := { left := x, low := y, right := x + side "width" .across 1.2, high := y + side "height" .down 1.2 }
  if isOnPage then frame else frame.transform (onto box)

end Svg

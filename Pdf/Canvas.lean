import Pdf.Face
import Pdf.Layers
import Pdf.Picture
import Pdf.Shading

/-! The state of a page while its content stream runs, and what each kind of operator does to it. Paths
are kept in the space of the page. -/

namespace Pdf

/-- What colour operators select. A pattern that has no colours of its own is painted in `color`. -/
inductive Ink where
  | plain (color : Color)
  | pattern (pattern : Object) (color : Color)
deriving Inhabited

structure SoftMask where
  kind : MaskKind
  group : Object
  matrix : Matrix
  /-- What lies under the group when its brightness is the mask. -/
  backdrop : Option Color := none
deriving Inhabited

/-- A command to undo before the graphics state it belongs to is left. -/
inductive Opened where
  | save
  | mask (mask : SoftMask)
deriving Inhabited

/-- What `q` saves and `Q` restores. -/
structure Graphics where
  matrix : Matrix := {}
  pen : Pen := {}
  fillSpace : ColorSpace := .gray
  strokeSpace : ColorSpace := .gray
  fill : Ink := .plain {}
  stroke : Ink := .plain {}
  fillAlpha : Float := 1
  strokeAlpha : Float := 1
  blend : BlendMode := .normal
  face : Option Face := none
  size : Float := 0
  characterSpacing : Float := 0
  wordSpacing : Float := 0
  stretch : Float := 1
  leading : Float := 0
  rise : Float := 0
  mode : Nat := 0
  /-- Newest first. -/
  opened : List Opened := []
deriving Inhabited

/-- What stays the same while one content stream runs. -/
structure Context where
  file : File
  layers : Layers := .ofFile file
  /-- Finds the font that an entry of a resource dictionary stands for. -/
  face : Object → Face
  /-- Images and pictures that need not be read again, by their names. -/
  images : Std.HashMap UInt64 Image := {}
  figures : Std.HashMap UInt64 Figure := {}
  /-- Images with more pixels stay packed. -/
  mostUnpacked? : Option Nat := none
  /-- The page, in its own space. -/
  bounds : Rectangle
  resources : Dict := {}
  /-- The images and forms among them by their names. A plot can have ten thousand. -/
  objects : Thunk (Std.HashMap String Object) := .mk fun _ => .ofArray (file.getDict resources "XObject").entries
  /-- The space the stream starts in, which its patterns are placed by. -/
  base : Matrix := {}

/-- The same with other resources. -/
def Context.withResources (context : Context) (resources : Dict) : Context :=
  let { file, layers, face, images, figures, mostUnpacked?, bounds, base, .. } := context
  { file, layers, face, images, figures, mostUnpacked?, bounds, base, resources }

/-- A marked piece of content that has not ended yet. -/
structure Mark where
  /-- What `Canvas.isHidden` was before it. -/
  wasHidden : Bool
  /-- What its text really is, if the file says so, and how many spans of text came before it. -/
  actualText? : Option (String × Nat)

/-- A sign above or below a letter. It waits until the letters on both sides of it are there, of which one is its own. -/
structure Sign where
  span : TextSpan
  /-- The middle of what one sees of it, on the page. -/
  x : Float
  y : Float

/-- A form that only paints shapes, in the colours that it is given. -/
structure Stamp where
  /-- From the space of the form to the one that it is drawn in, where the box is. -/
  matrix : Matrix
  box : Rectangle
  /-- The pen that it was given. -/
  pen : Pen
  /-- The outline of each shape, as its index among the glyphs of the page, the rule that it is filled by, and the pen that strokes it. -/
  shapes : Array (Nat × Option FillRule × Option Pen)

/-- What is known of a form that has been drawn. -/
inductive Form where
  | once
  | stamp (stamp : Stamp)
  /-- It can be no stamp. -/
  | other

structure Canvas where
  graphics : Graphics := {}
  saved : List Graphics := []
  path : Path := #[]
  /-- The current point, and the start of the subpath that it belongs to. -/
  x : Float := 0
  y : Float := 0
  startX : Float := 0
  startY : Float := 0
  /-- Set by `W` until the path it applies to has been painted. -/
  clipRule : Option FillRule := none
  textMatrix : Matrix := {}
  lineMatrix : Matrix := {}
  textClip : Path := #[]
  /-- The text shown since the last gap. -/
  span : TextSpan := { text := "", width := 0, place := {} }
  signs : Array Sign := #[]
  /-- Set by glyphs that take the colour of the text they are part of. -/
  ignoresColor : Bool := false
  /-- Set inside a layer that is hidden. -/
  isHidden : Bool := false
  /-- Newest first. -/
  marks : List Mark := []
  commands : Array Command := #[]
  /-- Whether a blend mode has been set that reaches beyond the innermost group. -/
  blends : Bool := false
  glyphs : Array Glyph := #[]
  images : Array Image := #[]
  text : Array TextSpan := #[]
  pictures : Array Inset := #[]
  figures : Array Figure := #[]
  /-- How many glyphs and pictures the page has shown. -/
  shown : Nat := 0
  /-- Set where glyphs do not count: inside a picture, a pattern or a mask. -/
  isApart : Bool := false
  glyphIndex : Std.HashMap (Nat × Nat) Nat := {}
  imageIndex : Std.HashMap Nat Nat := {}
  /-- Forms that may be drawn often, by the `hash` of all that is in them. -/
  forms : Std.HashMap UInt64 Form := {}
  /-- Some of them that are stamps, by the names that they have among the resources of the stream. -/
  stamps : Std.HashMap String Stamp := {}
  /-- Colour spaces that the page has used, by the object that describes them. -/
  spaces : Std.HashMap Nat ColorSpace := {}
  /-- How many more operators and characters the page may take. Forms that draw each other many times over could
  otherwise go on for ever, and a browser tab has no room for what much more than this many draw. -/
  budget : Nat := 10000000
  /-- Whether nothing has been left out because it would take too much. -/
  isWhole : Bool := true
deriving Inhabited

/-- Runs a content stream, leaving nothing open that it opened. -/
abbrev Run := Context → ByteArray → Canvas → Canvas

/-- Whether a command changes how the page looks by itself. -/
def Command.paints : Command → Bool
  | .fill .. | .stroke .. | .glyph .. | .stamp .. | .text .. | .image .. => true
  | _ => false

/-- The same commands with only so much of their paint, if they paint once at most. What paints several times would show through itself. -/
def fade? (alpha : Float) (commands : Array Command) : Option (Array Command) := do
  guard (commands.countP (·.paints) ≤ 1)
  commands.mapM fun
    | .fill path rule paint => some (.fill path rule (paint.withAlpha alpha))
    | .stroke path pen paint => some (.stroke path pen (paint.withAlpha alpha))
    | .glyph glyph place paint => some (.glyph glyph place (paint.withAlpha alpha))
    | .stamp glyph place (some (rule, color)) none => some (.stamp glyph place (some (rule, color.withAlpha alpha)) none)
    | .stamp glyph place none (some (pen, color)) => some (.stamp glyph place none (some (pen, color.withAlpha alpha)))
    | .text span font paint => some (.text span font (paint.withAlpha alpha))
    | .image image place opacity => some (.image image place (opacity * alpha))
    | .clip path rule => some (.clip path rule)
    | .save => some .save
    | .restore => some .restore
    | _ => none

namespace Canvas

@[inline] def emit (command : Command) (canvas : Canvas) : Canvas :=
  if canvas.isHidden && command.paints then canvas else { canvas with commands := canvas.commands.push command }

@[inline] def spend (cost : Nat) (canvas : Canvas) : Canvas :=
  { canvas with budget := canvas.budget - cost }

/-- Notes that something is missing because it would take too much. -/
def leaveOut (canvas : Canvas) : Canvas := { canvas with isWhole := false }

/-- Makes a clip or blend mode that is about to be set end with the current graphics state. -/
def isolate (canvas : Canvas) : Canvas :=
  match canvas.graphics.opened with
  | .save :: _ => canvas
  | opened => { canvas with graphics := { canvas.graphics with opened := .save :: opened } }.emit .save

def clip (path : Path) (rule : FillRule) (canvas : Canvas) : Canvas :=
  canvas.isolate.emit (.clip path rule)

/-- Runs `action` as a stream of its own, which starts from the current graphics state and leaves it as it
was. Its glyphs only count if it is a `part` of the page. -/
def nest (canvas : Canvas) (matrix : Matrix) (action : Canvas → Canvas) (isPart : Bool := false) : Canvas :=
  let { graphics, saved, path, x, y, startX, startY, clipRule, textMatrix, lineMatrix, textClip, ignoresColor,
        isHidden, isApart, marks, stamps, .. } := canvas
  let canvas := action { canvas with
    graphics := { graphics with matrix, opened := [] }, saved := [], path := #[], clipRule := none, textClip := #[]
    isApart := isApart || !isPart, marks := [], stamps := {} }
  { canvas with
    graphics, saved, path, x, y, startX, startY, clipRule, textMatrix, lineMatrix, textClip, ignoresColor, isHidden
    isApart, marks, stamps }

/-- Runs `action`, and takes the commands that it makes off the canvas again. The others are set aside meanwhile, because an array
is copied with each change for as long as something else holds it. -/
def collect (canvas : Canvas) (action : Canvas → Canvas) : Array Command × Canvas :=
  let { commands, .. } := canvas
  let canvas := action { canvas with commands := #[] }
  (canvas.commands, { canvas with commands })

/-- Runs the content of a form XObject. -/
def runForm (run : Run) (context : Context) (form : Object) (canvas : Canvas) (isPart : Bool := false) : Canvas :=
  let { file, .. } := context
  let dict := form.toDict
  let matrix := (Matrix.ofFloats? (file.getFloats dict "Matrix")).getD {} * canvas.graphics.matrix
  let context := match file.get dict "Resources" with
    | .dict resources => context.withResources resources
    | _ => context
  canvas.nest matrix (isPart := isPart) fun canvas =>
    let canvas := match Rectangle.ofFloats? (file.getFloats dict "BBox") with
      | some box => canvas.clip (box.path.transform matrix) .nonzero
      | none => canvas
    let content := file.streamData form
    run { context with base := matrix } content (canvas.spend (20 + content.size / 64))

def paintMask (run : Run) (context : Context) (mask : SoftMask) (canvas : Canvas) : Canvas :=
  let canvas := canvas.emit (.beginMask mask.kind)
  let canvas := match mask.backdrop with
    | some color => canvas.emit (.fill context.bounds.path .nonzero (.solid color))
    | none => canvas
  let graphics := canvas.graphics
  let canvas := runForm run context mask.group { canvas with graphics := { matrix := mask.matrix } }
  { canvas with graphics }.emit .endGroup

/-- Undoes what the current graphics state opened. -/
def close (run : Run) (context : Context) (canvas : Canvas) : Canvas :=
  let canvas := canvas.graphics.opened.foldl (init := canvas) fun canvas opened =>
    match opened with
    | .save => canvas.emit .restore
    | .mask mask => canvas.paintMask run context mask
  { canvas with graphics := { canvas.graphics with opened := [] } }

def save (canvas : Canvas) : Canvas :=
  { canvas with saved := canvas.graphics :: canvas.saved, graphics := { canvas.graphics with opened := [] } }

def restore (run : Run) (context : Context) (canvas : Canvas) : Canvas :=
  match canvas.saved with
  | [] => canvas
  | graphics :: saved => { canvas.close run context with graphics, saved }

/-- Closes everything a stream left open. -/
def finish (run : Run) (context : Context) (canvas : Canvas) : Canvas :=
  (canvas.saved.length.fold (init := canvas) fun _ _ canvas => canvas.restore run context).close run context

/-- Draws a form XObject. One that is a transparency group is faded and blended as a whole. If it is an isolated one, what is
in it does not blend with what is behind it. -/
def drawForm (run : Run) (context : Context) (form : Object) (canvas : Canvas) (isPart : Bool := false) : Canvas :=
  let { graphics, blends, .. } := canvas
  let group := context.file.getDict form.toDict "Group"
  let isGroup := (context.file.get group "S").toName? == some "Transparency"
  if isGroup && (graphics.fillAlpha != 1 || graphics.blend != .normal) then
    let (commands, canvas) := { canvas with graphics := { graphics with fillAlpha := 1, strokeAlpha := 1, blend := .normal } }
      |>.collect (·.runForm run context form isPart)
    let commands := (fade? graphics.fillAlpha commands).getD
      (#[Command.beginGroup graphics.fillAlpha graphics.blend, .blend .normal] ++ commands |>.push .endGroup)
    { canvas with graphics, blends, commands := canvas.commands ++ commands }
  else if isGroup && context.file.isTrue group "I" then
    let (commands, canvas) := { canvas with blends := false }.collect (·.runForm run context form isPart)
    let commands := if canvas.blends then #[Command.beginGroup 1 .normal] ++ commands |>.push .endGroup else commands
    { canvas with blends, commands := canvas.commands ++ commands }
  else canvas.runForm run context form isPart

end Canvas

end Pdf

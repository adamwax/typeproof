import Pdf.Fill

/-! Finding out what has to be painted again when a page has changed. A letter moves a few lines at most, and the rest of the page can stay
on its canvas as it is. -/

namespace Web

open Pdf (Rectangle)

/-- Where a command paints, or where it has the others after it paint. -/
private def boxOf? (outlines : Array Rectangle) : Pdf.Command → Option Rectangle
  | .fill path .. | .clip path _ => some path.bounds
  | .stroke path pen _ => some (path.bounds.widen pen.reach)
  | .glyph glyph place _ => (outlines[glyph]?).map (·.transform place)
  | .stamp glyph place _ stroke? => (outlines[glyph]?).map fun box => (stroke?.elim box (box.widen ·.1.reach)).transform place
  -- A letter in a font of the browser's own is not as wide or as high as the one that the file means.
  | .text span .. => some (({ left := -1, low := -1, right := span.width + 1, high := 2 } : Rectangle).transform span.place)
  | .image _ place _ => some (({ left := 0, low := 0, right := 1, high := 1 } : Rectangle).transform place)
  | _ => none

/-- A drawing, and the part of the page that each of its commands is for. -/
structure Scene where
  drawing : Pdf.Drawing
  boxes : Thunk (Array (Option Rectangle))
deriving Inhabited

namespace Scene

def ofDrawing (drawing : Pdf.Drawing) : Scene where
  drawing
  boxes := .mk fun _ => drawing.commands.map (boxOf? (drawing.glyphs.map (·.outline.bounds)))

def box? (scene : Scene) (index : Nat) : Option Rectangle := (scene.boxes.get[index]?).join

/-- Where the commands from `start` to `stop` paint, unless they also change how those after them are painted. -/
private def reach? (scene : Scene) (start stop : Nat) : Option Rectangle := do
  let mut part := Pdf.Path.bounds #[]
  let mut depth := 0
  for index in [start:stop] do
    match ← scene.drawing.commands[index]? with
    | .save | .beginGroup .. => depth := depth + 1
    | .restore | .endGroup =>
      guard (0 < depth)
      depth := depth - 1
    | .clip .. | .blend _ | .beginMask _ => guard (0 < depth)
    | _ => part := part.join (← scene.box? index)
  guard (depth == 0)
  return part

/-- Whether two commands paint the same. Each drawing counts its glyphs and images in its own way. -/
def agree (old new : Pdf.Drawing) : Pdf.Command → Pdf.Command → Bool
  | .glyph glyph place paint, .glyph other place' paint' => place == place' && paint == paint' &&
    match old.glyphs[glyph]?, new.glyphs[other]? with
    | some glyph, some other => glyph.name == other.name
    | _, _ => false
  | .stamp glyph place fill? stroke?, .stamp other place' fill'? stroke'? => place == place' && fill? == fill'? && stroke? == stroke'? &&
    match old.glyphs[glyph]?, new.glyphs[other]? with
    | some glyph, some other => glyph.name == other.name
    | _, _ => false
  | .image image place alpha, .image other place' alpha' => place == place' && alpha == alpha' &&
    match old.images[image]?, new.images[other]? with
    | some image, some other => image.name == other.name
    | _, _ => false
  | command, other => command == other

/-- How many steps hold, one after the other. -/
@[specialize] private def countWhile (holds : Nat → Bool) (most : Nat) (count : Nat := 0) : Nat :=
  if count < most then if holds count then countWhile holds most (count + 1) else count else count
termination_by most - count

/-- The part of the page where `new` looks different from `old`. There is none if that may be anywhere. -/
def difference? (old new : Scene) : Option Rectangle := do
  guard (old.drawing.width == new.drawing.width && old.drawing.height == new.drawing.height)
  let (before, after) := (old.drawing.commands, new.drawing.commands)
  let agree (index index' : Nat) : Bool := match before[index]?, after[index']? with
    | some command, some other => Scene.agree old.drawing new.drawing command other
    | _, _ => false
  let least := min before.size after.size
  let start := countWhile (fun step => agree step step) least
  let rest := countWhile (fun step => agree (before.size - 1 - step) (after.size - 1 - step)) (least - start)
  return (← old.reach? start (before.size - rest)).join (← new.reach? start (after.size - rest))

/-- Whether every line of a path runs straight across or straight down. -/
private def isUpright (path : Pdf.Path) : Bool := Id.run do
  let mut (x, y) := (0, 0)
  let mut start := (0, 0)
  for segment in path do
    match segment with
    | .move x' y' =>
      unless x == start.1 || y == start.2 do return false
      (x, y) := (x', y')
      start := (x', y')
    | .line x' y' =>
      unless x == x' || y == y' do return false
      (x, y) := (x', y')
    | .curve .. => return false
    | .close =>
      unless x == start.1 || y == start.2 do return false
      (x, y) := start
  return x == start.1 || y == start.2

/-- Whether a part of what a command paints looks the same by itself. Where a browser cuts through a shape, those of its edges that are
round or run slantwise come out a little different. -/
private def canBeCut : Pdf.Command → Bool
  | .fill path .. | .clip path _ => isUpright path
  | .stroke path pen _ => isUpright path && pen.cap != .round && pen.join == .miter
  | .glyph .. | .stamp .. => false
  | .image _ place _ => place.b == 0 && place.c == 0 || place.a == 0 && place.d == 0
  | _ => true

/-- The part, together with all shapes that would be cut through closer to it than `margin`. There is none if one follows the other all
over the page. -/
def around? (scene : Scene) (part : Rectangle) (margin : Float) : Option Rectangle := do
  let mut part := part
  for _ in [0:8] do
    let near := part.widen margin
    let all := scene.drawing.commands.size.fold (init := part) fun index _ all =>
      match scene.box? index with
      | some box => if near.meets box && !canBeCut scene.drawing.commands[index] then all.join box else all
      | none => all
    if all == part then return part
    part := all
  none

/-- What lies between `save` and `restore`, or a group. -/
private structure Frame where
  /-- Where it starts among the commands that are kept. -/
  start : Nat
  /-- Whether something in it is painted. -/
  isSeen : Bool := false
  /-- Set from the start of a group's mask on. What that shows does not count, because it only lets the group through. -/
  isMask : Bool := false

private def Frame.see (frame : Frame) : Frame := if frame.isMask then frame else { frame with isSeen := true }

/-- What has to be painted for a part of the page: the commands that paint there, and what they need around them. -/
def within (scene : Scene) (part : Rectangle) : Array Pdf.Command := Id.run do
  let mut kept : Array Pdf.Command := #[]
  let mut open_ : List Frame := []
  for h : index in [0:scene.drawing.commands.size] do
    let command := scene.drawing.commands[index]
    match command with
    | .save | .beginGroup .. =>
      open_ := { start := kept.size } :: open_
      kept := kept.push command
    | .beginMask _ =>
      open_ := open_.modifyHead ({ · with isMask := true })
      kept := kept.push command
    | .clip .. | .blend _ => kept := kept.push command
    | .restore | .endGroup => match open_ with
      | { start, isSeen := false, .. } :: others =>
        open_ := others
        kept := kept.shrink start
      | frames =>
        open_ := frames.tail.modifyHead Frame.see
        kept := kept.push command
    | _ =>
      if (scene.box? index).any part.meets then
        open_ := open_.modifyHead Frame.see
        kept := kept.push command
  return kept

end Scene

end Web

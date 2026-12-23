import Pdf.Operands
import Pdf.ShowText

/-! Forms that only paint shapes. A plot has one for each kind of mark and can draw it ten thousand times, so it is read once. -/

namespace Pdf

open Syntax in
/-- Whether a content stream only paints shapes, and leaves it to others to choose their colours. -/
partial def paintsShapes (data : ByteArray) (position : Nat := 0) : Bool :=
  let start := skipSpace data position
  let byte := byteAt data start
  if start ≥ data.size then true
  else if isRegular byte && !startsNumber byte then
    let stop := skipWhile isRegular data start
    isAboutShapes (operator data start stop) && paintsShapes data stop
  else match object data start with
    | .ok (_, next) => paintsShapes data next
    | .error _ => false
where
  isAboutShapes : UInt32 → Bool
    | letters! "m" | letters! "l" | letters! "c" | letters! "v" | letters! "y" | letters! "h" | letters! "re" => true
    | letters! "f" | letters! "F" | letters! "f*" | letters! "B" | letters! "B*" | letters! "b" | letters! "b*" => true
    | letters! "S" | letters! "s" | letters! "n" | letters! "w" | letters! "J" | letters! "j" | letters! "M" | letters! "d" => true
    | _ => false

/-- The colours that shapes are filled and stroked with, unless there is a pattern among them. -/
def Graphics.colors? (graphics : Graphics) : Option (Color × Color) :=
  match graphics.fill, graphics.stroke with
  | .plain fill, .plain stroke => some (fill.withAlpha graphics.fillAlpha, stroke.withAlpha graphics.strokeAlpha)
  | _, _ => none

namespace Canvas

/-- The stamp that a name stands for, if the pen is still the one that it was made with. -/
def stampNamed? (name : String) (canvas : Canvas) : Option Stamp :=
  canvas.stamps[name]?.filter (·.pen == canvas.graphics.pen)

/-- What commands paint: outlines, each with the rule that it is filled by and the pen that strokes it after that. -/
def shapesOf (commands : Array Command) : Array (Path × Option FillRule × Option Pen) :=
  commands.foldl (init := #[]) fun shapes command => match command, shapes.back? with
    | .fill path rule _, _ => shapes.push (path, some rule, none)
    | .stroke path pen _, some (last, rule?, none) =>
      if last == path then shapes.pop.push (path, rule?, some pen) else shapes.push (path, none, some pen)
    | .stroke path pen _, _ => shapes.push (path, none, some pen)
    | _, _ => shapes

/-- Makes a stamp of a form that has been drawn before. There is none for one that does more than paint shapes, or whose box would cut
something off. -/
def makeStamp (run : Run) (context : Context) (name : String) (dict : Dict) (raw : ByteArray) (canvas : Canvas) :
    Option Stamp × Canvas := Id.run do
  if dict.contains "Group" || dict.contains "OC" then return (none, canvas)
  let { file, .. } := context
  let pen := canvas.graphics.pen
  let key := hash (Object.stream dict raw)
  match canvas.forms[key]? with
  | none => return (none, { canvas with forms := canvas.forms.insert key .once })
  | some .other => return (none, canvas)
  | some (.stamp stamp) =>
    if stamp.pen == pen then return (some stamp, { canvas with stamps := canvas.stamps.insert name stamp })
  | some .once => pure ()
  let canvas := { canvas with forms := canvas.forms.insert key .other }
  let content := file.streamData (.stream dict raw)
  let some box := Rectangle.ofFloats? (file.getFloats dict "BBox") | return (none, canvas)
  unless paintsShapes content do return (none, canvas)
  let { commands, budget, .. } := run context content { graphics := { pen }, budget := canvas.budget }
  let shapes := shapesOf commands
  -- Files round their numbers.
  let room := box.widen ((box.width + box.height) / 1000)
  unless shapes.all (fun (path, _, pen?) => room.join (path.bounds.widen (pen?.elim 0 (·.reach))) == room) do return (none, canvas)
  let matrix := (Matrix.ofFloats? (file.getFloats dict "Matrix")).getD {}
  let first := canvas.glyphs.size
  let stamp := { matrix, box := box.transform matrix, pen, shapes := shapes.mapIdx fun index (_, look) => (first + index, look) }
  return (some stamp, { canvas with
    budget, glyphs := canvas.glyphs ++ shapes.map ({ outline := ·.1 })
    forms := canvas.forms.insert key (.stamp stamp), stamps := canvas.stamps.insert name stamp })

/-- Paints the shapes of a stamp. -/
def press (stamp : Stamp) (fill stroke : Color) (canvas : Canvas) : Canvas :=
  let place := stamp.matrix * canvas.graphics.matrix
  stamp.shapes.foldl (init := canvas.endSigns) fun canvas (glyph, rule?, pen?) =>
    canvas.spend 1 |>.emit (.stamp glyph place (rule?.map (·, fill)) (pen?.map (·, stroke)))

end Canvas

end Pdf

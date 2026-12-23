import Ps.Operators.File
import Ps.Operators.Paint
import Ps.Operators.State
import Ps.Pattern

/-! What a program tells the PDF that becomes of it, with `pdfmark`. Pictures that it keeps to show them later are done here. Everything
else is noted down for whoever writes the PDF. -/

namespace Ps

open Pdf (Rectangle)

/-- The name in braces that the program knows something in the PDF by. -/
def nameOfObject (value : Value) : M Name := do
  let .array span _ := value | fail "typecheck"
  let #[.name name _] ← items span | fail "typecheck"
  return name

/-- Begins a picture that only appears where the program shows it. -/
def beginForm (name : Name) (box : Rectangle) : M Unit := do
  let { matrix, .. } ← graphics
  modify fun s => s.withPage fun page =>
    let { places, unit, .. } := page.canvas
    let canvas : Canvas := { places, unit, settings := { fill := none, line := none, stroke := none } }
    { page with canvas, unfinished := (page.canvas, name, { matrix, box }) :: page.unfinished }

def endForm : M Unit := do
  let { canvas, unfinished, .. } := (← get).page
  let (outer, name, form) :: unfinished := unfinished | fail "undefined"
  let { left, low, right, high } := form.box.transform form.matrix
  let dict : Pdf.Dict := ⟨#[("Type", .name "XObject"), ("Subtype", .name "Form"), ("BBox", realArray #[left, low, right, high]),
    ("Resources", .ref 1 0)]⟩
  let number ← newObject (deflated dict canvas.finish.out)
  modify fun s => s.withPage fun page =>
    let { images, forms, .. } := page.resources
    { page with canvas := outer, unfinished, resources := { page.resources with
        images := images.push number, forms := forms.insert name { form with image := images.size } } }

/-- Paints a picture as if the program painted it now. -/
def showForm (name : Name) : M Unit := do
  let some form := (← get).page.resources.forms[name]? | fail "typecheck"
  let some inverse := form.matrix.inverse? | fail "undefinedresult"
  paint fun g canvas =>
    let canvas := canvas.addInk (form.box.transform g.matrix) g.clip |>.setClip g.clip |>.endText
    canvas.write "q " |>.matrix (inverse * g.matrix) |>.write s!"cm\n/Im{form.image} Do\nQ\n"

/-- A value as an object of a PDF. One that a PDF cannot have, or that names another part of it, is null. -/
partial def objectOf (value : Value) (depth : Nat := 0) : M Pdf.Object := do
  if depth > 16 then fail "limitcheck"
  spend 1
  match value with
  | .bool value => return .bool value
  | .int value => return .int value
  | .real value => return Pdf.Embed.real value
  | .name name _ => return .name (← textOf name)
  | .string span _ => return .string (← bytesOf span)
  | .array span false => return .array (← (← items span).mapM (objectOf · (depth + 1)))
  | .dict block => return .dict (← entriesOf ((← get).dict block |>.entries.toArray.flatMap fun (key, value) => #[.ofKey key, value]) (depth + 1))
  | _ => return .null
where
  /-- Makes entries of keys and values that follow each other. -/
  entriesOf (values : Array Value) (depth : Nat) : M Pdf.Dict := do
    let mut entries := #[]
    for place in [0:values.size / 2] do
      if let .name key _ := values[2 * place]! then
        let object ← objectOf values[2 * place + 1]! depth
        if object != .null then entries := entries.push (← textOf key, object)
    return ⟨entries⟩

/-- Notes something down about the page or the document. -/
def takeNote (kind : String) (values : Array Value) : M Unit := do
  let first := values.getD 0 .null
  let (subject?, values) ← if first matches .array _ true then pure (some (← textOf (← nameOfObject first)), values.drop 1)
    else pure (none, values)
  let entries ← match values with
    | #[.dict block] => pure (← objectOf (.dict block)).toDict
    | _ => objectOf.entriesOf values 0
  let { matrix, .. } ← graphics
  let entries := match Rectangle.ofFloats? (entries.get "Rect" |>.toItems.filterMap (·.toFloat?)) with
    | some area =>
      let { left, low, right, high } := area.transform (matrix * .scale (1 / pageUnit) (1 / pageUnit))
      entries.insert "Rect" (realArray #[left, low, right, high])
    | none => entries
  modify (·.withPage fun page => { page with notes := page.notes.push { kind, subject?, entries } })

def marking : Array Operator := #[
  calling "pdfmark" fun run => do
    let .name kind _ ← pop | fail "typecheck"
    let count ← countToMark
    let values ← top count
    drop (count + 1)
    let value? (key : String) : M (Option Value) := do
      let key ← intern key
      let isKey : Value → Bool
        | .name name _ => name == key
        | _ => false
      return (values.findIdx? isKey).map fun place => values.getD (place + 1) .null
    match ← textOf kind with
    | "BP" =>
      let some (.array box _) ← value? "BBox" | fail "typecheck"
      let some box := ((← items box).mapM Value.toFloat?).bind Rectangle.ofFloats? | fail "typecheck"
      beginForm (← nameOfObject ((← value? "_objdef").getD .null)) box
    | "EP" => endForm
    | "SP" => showForm (← nameOfObject (values.getD 0 .null))
    | "SetTransparency" =>
      let share? (key : String) : M (Option Float) := return ((← value? key).bind Value.toFloat?).map (max 0 <| min 1 ·)
      let (fill?, line?) := (← share? "ca", ← share? "CA")
      updateMixing fun mixing => { mixing with fill := fill?.getD mixing.fill, line := line?.getD mixing.line }
      if let some mode ← value? "BM" then
        push mode
        setMixingMode
    | kind =>
      /- What is in a file belongs to the mark, and not to the program that goes on after it. -/
      for value in values do if let .file .. := value then discard <| drain run value
      if (← get).page.isInDocument then
        /- What nobody can make sense of is no reason to stop. -/
        try takeNote kind values
        catch
          | .error _ => return
          | signal => throw signal]

end Ps

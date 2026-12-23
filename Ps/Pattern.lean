import Ps.Image
import Ps.Show

/-! Colour spaces, patterns, and shadings. -/

namespace Ps

open Pdf (Object Matrix Rectangle)

def realArray (values : Array Float) : Object := .array (values.map (Pdf.Embed.real · 6))

/-! ## Functions and shadings -/

/-- Writes a function dictionary, which is the same in PDF but for where samples are. -/
partial def functionObject (run : Run) (value : Value) (depth : Nat := 0) : M Object := do
  if depth > 16 then fail "limitcheck"
  match value with
  | .array span _ => return .array (← (← items span).mapM (functionObject run · (depth + 1)))
  | .dict block =>
    let numbers (key : String) : M (Array (String × Object)) := do
      let values ← floatsIn block key #[]
      return if values.isEmpty then #[] else #[(key, realArray values)]
    let some type := (← entry? block "FunctionType").bind Value.toFloat? | fail "undefined"
    let mut entries : Array (String × Object) := #[("FunctionType", .int type.toInt64.toInt)]
    for key in ["Domain", "Range", "C0", "C1", "Bounds", "Encode", "Decode"] do entries := entries ++ (← numbers key)
    for key in ["BitsPerSample", "Order"] do
      if let some (.int value) ← entry? block key then entries := entries.push (key, .int value)
    if let some exponent := (← entry? block "N").bind Value.toFloat? then entries := entries.push ("N", Pdf.Embed.real exponent 6)
    if let some (.array span _) ← entry? block "Size" then
      entries := entries.push ("Size", .array ((← items span).map fun value => .int value.asFloat.toInt64.toInt))
    if let some parts ← entry? block "Functions" then entries := entries.push ("Functions", ← functionObject run parts (depth + 1))
    match ← entry? block "DataSource" with
    | some source =>
      let data ← drain run source
      return .ref (← newObject (deflated ⟨entries⟩ data)) 0
    | none => return .ref (← newObject (.dict ⟨entries⟩)) 0
  | _ => fail "typecheck"

/-- How many numbers follow the flag of a patch or a vertex in an array of data, besides its colours. -/
def meshPoints (type flag : Nat) : Nat × Nat :=
  match type, flag with
  | 6, 0 => (12, 4)
  | 6, _ => (8, 2)
  | 7, 0 => (16, 4)
  | 7, _ => (12, 2)
  | _, _ => (1, 1)

/-- Packs the numbers of a mesh, which PDF only takes as bits. -/
def packMesh (numbers : Array Float) (type components : Nat) : Array (String × Object) × ByteArray := Id.run do
  /- What each number is: a flag, a coordinate, or a component of a colour. -/
  let mut kinds : Array (Option Nat) := #[]
  let mut place := 0
  while place < numbers.size do
    let hasFlag := type != 5
    let flag := if hasFlag then (numbers.getD place 0).toUInt64.toNat else 0
    if hasFlag then kinds := kinds.push none
    let (points, colors) := meshPoints type flag
    kinds := kinds ++ (Array.replicate points #[some 0, some 1]).flatten
      ++ (Array.replicate colors ((Array.range components).map fun part => some (part + 2))).flatten
    place := kinds.size
  let mut found : Array (Float × Float) := .replicate (components + 2) (1e30, -1e30)
  for number in numbers, kind in kinds do
    if let some kind := kind then found := found.modify kind fun (low, high) => (min low number, max high number)
  let limits := found.map fun (low, high) => if low < high then (low, high) else (low, low + 1)
  let mut data := ByteArray.empty
  for number in numbers, kind in kinds do
    match kind with
    | none => data := data.push number.toUInt8
    | some kind =>
      let (low, high) := limits.getD kind (0, 1)
      let bytes := if kind < 2 then 4 else 2
      let word := ((number - low) / (high - low) * (256 ^ bytes - 1 : Nat).toFloat).round.toUInt64
      data := Pdf.Builder.bigEndian word.toNat bytes data
  let entries : Array (String × Object) := #[("BitsPerCoordinate", 32), ("BitsPerComponent", 16),
    ("Decode", .array (limits.flatMap fun (low, high) => #[Pdf.Embed.real low 6, Pdf.Embed.real high 6]))]
  return (if type == 5 then entries else entries.push ("BitsPerFlag", 8), data)

/-- Writes a shading, and returns its place among the page's. -/
def shadingObject (run : Run) (block : Nat) : M Nat := do
  let some (.int type) ← entry? block "ShadingType" | fail "undefined"
  let some space ← entry? block "ColorSpace" | fail "undefined"
  let (object, components) ← spaceObject run space
  let mut entries : Array (String × Object) := #[("ShadingType", .int type), ("ColorSpace", object)]
  for key in ["Background", "BBox", "Coords", "Domain", "Matrix"] do
    let values ← floatsIn block key #[]
    if !values.isEmpty then entries := entries.push (key, realArray values)
  if let some (.bool value) ← entry? block "AntiAlias" then entries := entries.push ("AntiAlias", .bool value)
  if let some (.array span _) ← entry? block "Extend" then
    entries := entries.push ("Extend", .array ((← items span).map fun value => match value with | .bool value => .bool value | _ => .bool false))
  let hasFunction ← match ← entry? block "Function" with
    | some function =>
      entries := entries.push ("Function", ← functionObject run function)
      pure true
    | none => pure false
  if let some (.int value) ← entry? block "VerticesPerRow" then entries := entries.push ("VerticesPerRow", .int value)
  let shading : Object ← match ← entry? block "DataSource" with
    | some (.array span _) =>
      let some numbers := (← items span).mapM Value.toFloat? | fail "typecheck"
      spend numbers.size
      let (more, data) := packMesh numbers type.toNat (if hasFunction then 1 else components)
      pure (deflated ⟨entries ++ more⟩ data)
    | some source =>
      for key in ["BitsPerCoordinate", "BitsPerComponent", "BitsPerFlag"] do
        if let some (.int value) ← entry? block key then entries := entries.push (key, .int value)
      let decode ← floatsIn block "Decode" #[]
      let data ← drain run source
      pure (deflated ⟨entries.push ("Decode", realArray decode)⟩ data)
    | none => pure (.dict ⟨entries⟩)
  let number ← newObject shading
  modifyGet fun s => (s.page.resources.shadings.size, s.withPage fun page =>
    { page with resources := { page.resources with shadings := page.resources.shadings.push number } })

/-- Fills everything that the clipping path lets through with a shading. -/
def fillShading (run : Run) (block : Nat) : M Unit := do
  let shading ← shadingObject run block
  let area := (← get).page.area
  paint fun g canvas =>
    let canvas := canvas.addInk area g.clip |>.setClip g.clip |>.endText
    canvas.write "q " |>.matrix g.matrix |>.write s!"cm\n/Sh{shading} sh\nQ\n"

/-! ## Patterns -/

/-- Makes a pattern from a dictionary and a matrix, with its coordinates fixed to the page. -/
def makePattern : M Unit := do
  let change ← matrixOf (← popArray)
  let block ← popDict
  let { entries, capacity } := (← get).dict block
  let pattern ← newDict capacity entries
  storeEntry pattern "Implementation" (.int (← newSerial))
  storeEntry pattern " Matrix" (← newArray (matrixValues (change * (← graphics).matrix)))
  push (.dict pattern)

/-- Writes a pattern the first time that it is painted with, and returns its place among the page's. -/
def patternNumber (run : Run) (pattern : Nat) : M Nat := do
  let some (.int serial) ← entry? pattern "Implementation" | fail "typecheck"
  let some (.array span _) ← entry? pattern " Matrix" | fail "typecheck"
  if let some number := (← get).page.resources.patternOf[serial.toNat]? then return number
  let matrix ← matrixOf span
  /- Patterns go by the coordinates that the page begins with, where the unit is the point. -/
  let points : Matrix := .scale (1 / pageUnit) (1 / pageUnit)
  let object : Object ← match ← entry? pattern "PatternType" with
    | some (.int 2) =>
      let some (.dict shading) ← entry? pattern "Shading" | fail "undefined"
      let place ← shadingObject run shading
      let number := (← get).page.resources.shadings.getD place 0
      pure (.dict ⟨#[("Type", .name "Pattern"), ("PatternType", 2), ("Shading", .ref number 0),
        ("Matrix", matrixObject (matrix * points))]⟩)
    | _ =>
      let #[left, low, right, high] ← floatsIn pattern "BBox" #[] | fail "rangecheck"
      let some stepX := (← entry? pattern "XStep").bind Value.toFloat? | fail "undefined"
      let some stepY := (← entry? pattern "YStep").bind Value.toFloat? | fail "undefined"
      let some procedure ← entry? pattern "PaintProc" | fail "undefined"
      let isShape := match ← entry? pattern "PaintType" with | some (.int 2) => true | _ => false
      let tiling := match ← entry? pattern "TilingType" with | some (.int value) => value | _ => 1
      let scale := matrix.scaleFactor
      let scale := if scale > 0 && scale.isFinite then scale else 1
      let begin_ (_ : Graphics) : Graphics := { matrix := .scale scale scale }
      let box : Rectangle := { left := min left right * scale, low := min low high * scale, right := max left right * scale, high := max low high * scale }
      let (canvas, _) ← withCanvas { places := 2, isShape, unit := pageUnit } box begin_ do
        push (.dict pattern)
        run procedure
      let dict : Pdf.Dict := ⟨#[("Type", .name "Pattern"), ("PatternType", 1), ("PaintType", if isShape then 2 else 1),
        ("TilingType", .int tiling), ("BBox", realArray #[box.left, box.low, box.right, box.high]),
        ("XStep", Pdf.Embed.real (stepX * scale) 6), ("YStep", Pdf.Embed.real (stepY * scale) 6), ("Resources", .ref 1 0),
        ("Matrix", matrixObject (.scale (1 / scale) (1 / scale) * matrix * points))]⟩
      pure (deflated dict canvas.finish.out)
  let number ← newObject object
  modifyGet fun s => (s.page.resources.patterns.size, s.withPage fun page => { page with resources := { page.resources with
    patterns := page.resources.patterns.push number
    patternOf := page.resources.patternOf.insert serial.toNat page.resources.patterns.size } })
where
  matrixObject (m : Matrix) : Object := .array (#[m.a, m.b, m.c, m.d, m.e, m.f].map (Pdf.Embed.real · 8))

/-! ## Colour spaces -/

/-- The operands of `setcolor` that are numbers, for a space with so many of them. -/
def popColor (count : Nat) : M (Array Float) := popFloats count

/-- Makes a colour of the current space current. -/
def setColor (run : Run) : M Unit := do
  let g ← graphics
  let space ← currentSpace
  let (family, parts) ← familyOf space
  if family == "Pattern" then
    match ← pop with
    | .dict pattern =>
      let isShape := match ← entry? pattern "PaintType" with | some (.int 2) => true | _ => false
      let isTiled := match ← entry? pattern "PatternType" with | some (.int 2) => false | _ => true
      let color ← if isShape && isTiled && parts.size > 1 then
          let numbers ← popColor (← componentsOf (parts.getD 1 .null))
          pure (match ← paintOf run (parts.getD 1 .null) numbers with
            | .gray level => #[level]
            | .rgb red green blue => #[red, green, blue]
            | .cmyk cyan magenta yellow black => #[cyan, magenta, yellow, black]
            | .pattern .. => #[])
        else pure #[]
      let number ← patternNumber run pattern
      updateGraphics fun g => { g with paint := .pattern number color, color := #[.dict pattern] }
    | _ => fail "typecheck"
  else
    let numbers ← popColor (← componentsOf space)
    let paint ← transferred run (← paintOf run space numbers)
    updateGraphics fun _ => { g with paint, color := numbers.map .ofFloat }

def setColorSpace (run : Run) : M Unit := do
  let space ← pop
  let space ← match space with
    | .name .. => pure space
    | .array span _ => pure (.array span false)
    | _ => fail "typecheck"
  let (family, parts) ← familyOf space
  let start : Array Float ← match family with
    | "Pattern" => pure #[]
    | "DeviceCMYK" => pure #[0, 0, 0, 1]
    | "Separation" | "DeviceN" => pure (.replicate (← componentsOf space) 1)
    | "Indexed" =>
      if parts.size < 4 then fail "rangecheck"
      pure #[0]
    | _ => pure (.replicate (← componentsOf space) 0)
  if family == "Pattern" then updateGraphics fun g => { g with space, color := #[] }
  else
    let paint ← transferred run (← paintOf run space start)
    updateGraphics fun g => { g with space, paint, color := start.map .ofFloat }

def coloring : Array Operator := #[
  calling "setcolorspace" setColorSpace,
  plain "currentcolorspace" do
    match ← currentSpace with
    | .name name _ => push (← newArray #[.name name false])
    | space => push space,
  calling "setcolor" setColor,
  plain "currentcolor" do
    let g ← graphics
    if g.color.isEmpty then
      match g.paint with
      | .gray level => pushReal level
      | .rgb red green blue => for value in [red, green, blue] do pushReal value
      | .cmyk cyan magenta yellow black => for value in [cyan, magenta, yellow, black] do pushReal value
      | .pattern .. => return
    else for value in g.color do push value,
  plain "makepattern" makePattern,
  calling "setpattern" fun run => do
    let space ← currentSpace
    let (family, _) ← familyOf space
    if family != "Pattern" then
      let pattern ← newArray #[.name (← intern "Pattern") false, space]
      updateGraphics fun g => { g with space := pattern }
    setColor run,
  calling "shfill" fun run => do fillShading run (← popDict)]

end Ps

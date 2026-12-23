import Ps.Operators.File
import Ps.Show
import Ps.Stroke

/-! Operators for what a printer does besides painting, and for things that a program keeps to run or paint again. -/

namespace Ps

open Pdf (Matrix Path)

/-- What `internaldict` wants to hear before it hands out its dictionary. -/
def internalKey : Int := 1183615869

/-- Runs the encrypted part of a font, which finds the names of `systemdict` first. -/
def runEncrypted (run : Run) : M Unit := do
  let under ← match ← pop with
    | .file number _ => pure number
    | .string span _ => newFile { data := ← bytesOf span }
    | _ => fail "typecheck"
  let number ← openCipher run under
  let place := (← get).memory.scopes.size
  beginDict Machine.systemDict
  run (.file number true)
  updateScopes fun scopes => if scopes[place]? == some Machine.systemDict then scopes.eraseIdxIfInBounds place else scopes

/-! ## User paths -/

/-- The operators that a user path may hold, in the order of their codes, with how many numbers each takes. -/
def pathOperators : Array (String × Nat) := #[("setbbox", 4), ("moveto", 2), ("rmoveto", 2), ("lineto", 2), ("rlineto", 2),
  ("curveto", 6), ("rcurveto", 6), ("arc", 5), ("arcn", 5), ("arct", 5), ("closepath", 0), ("ucache", 0)]

/-- Adds a user path to the current one. Its operators mean what they do in `systemdict`. -/
def appendUserPath (run : Run) (path : Value) : M Unit := do
  let .array span _ := path | fail "typecheck"
  let perform (key : Nat) : M Unit := do
    let some operator ← find? Machine.systemDict key | fail "typecheck"
    run operator
  match ← items span with
  | #[numbers, .string codes _] =>
    let numbers ← numbersOf numbers
    let mut place := 0
    let mut repeats := 1
    for code in ← bytesOf codes do
      if code > 32 then repeats := code.toNat - 32
      else
        let some (name, count) := pathOperators[code.toNat]? | fail "typecheck"
        for _ in [0:repeats] do
          if place + count > numbers.size then fail "rangecheck"
          for number in numbers.extract place (place + count) do pushReal number
          place := place + count
          perform ((← intern name) * 8)
        repeats := 1
  | values => for value in values do
    match value with
    | .name name _ => perform (name * 8)
    | .operator _ => run value
    | value => if value.isNumber then push value else fail "typecheck"

/-- Does something with a user path, and leaves the current path as it is. -/
def withUserPath (run : Run) (path : Value) (action : M Unit) : M Unit := do
  discard <| walled (·.newPath) do
    appendUserPath run path
    action

/-- Strokes a user path, with a matrix for the pen if there is one, or does something else with it and that matrix. -/
def strokeUserPath (run : Run) (action : Path → Matrix → M Unit) : M Unit := do
  let isMatrix ← match ← peek with
    | .array span _ => pure (span.length == 6 && (← items span).all Value.isNumber)
    | _ => pure false
  let nib ← if isMatrix then matrixOf (← popArray) else pure {}
  let path ← pop
  withUserPath run path do
    let { path, matrix, .. } ← graphics
    action path (nib * matrix)

/-- The current path as a user path. -/
def toUserPath : M Unit := do
  let isCached ← popBool
  let { left, low, right, high } ← pathBounds
  let { path, matrix, .. } ← graphics
  let some inverse := matrix.inverse? | fail "undefinedresult"
  let word (name : String) : M Value := return .name (← intern name) true
  let numbers (values : Array Float) : Array Value := values.map Value.ofFloat
  let mut values : Array Value := #[]
  if isCached then values := values.push (← word "ucache")
  values := (values ++ numbers #[left, low, right, high]).push (← word "setbbox")
  let moveTo ← word "moveto"
  let lineTo ← word "lineto"
  let curveTo ← word "curveto"
  let closePath ← word "closepath"
  for segment in path.transform inverse do
    values := match segment with
      | .move x y => (values ++ numbers #[x, y]).push moveTo
      | .line x y => (values ++ numbers #[x, y]).push lineTo
      | .curve x₁ y₁ x₂ y₂ x y => (values ++ numbers #[x₁, y₁, x₂, y₂, x, y]).push curveTo
      | .close => values.push closePath
  push (← newArray values true)

/-! ## Whether a point is inside -/

/-- How often a path without curves goes around a point. -/
def windings (path : Path) (x y : Float) : Int := Id.run do
  let mut count : Int := 0
  for { points, .. } in tracksOf path do
    let mut last := points.back?.getD (0, 0)
    for point in points do
      let isUpwards := last.2 ≤ y && y < point.2
      let isDownwards := point.2 ≤ y && y < last.2
      if (isUpwards || isDownwards) && x < last.1 + (point.1 - last.1) * (y - last.2) / (point.2 - last.2) then
        count := count + if isUpwards then 1 else -1
      last := point
  return count

/-- Says whether a fill of the current path would reach the point that is on the stack. -/
def testFill (rule : Pdf.FillRule) : M Unit := do
  withPair fun x y => do
    let { path, matrix, .. } ← graphics
    spend path.size
    let count := windings (flattened path (·.near 0.5)) (matrix.applyX x y) (matrix.applyY x y)
    pushBool (if rule == .evenOdd then count % 2 != 0 else count != 0)

def testStroke : M Unit := do
  discard <| walled id do
    outlineStroke
    testFill .nonzero

/-! ## Forms -/

/-- Paints a form, which is a picture that a program can paint more than once. -/
def paintForm (run : Run) (form : Nat) : M Unit := do
  let some (.array matrix _) ← entry? form "Matrix" | fail "undefined"
  let some procedure ← entry? form "PaintProc" | fail "undefined"
  let #[left, low, right, high] ← floatsIn form "BBox" #[] | fail "undefined"
  let matrix ← matrixOf matrix
  discard <| walled (fun g => { g.newPath with matrix := matrix * g.matrix }) do
    clipTo (rectanglePath (← graphics).matrix left low (right - left) (high - low)) .nonzero
    push (.dict form)
    run procedure

/-! ## The printer -/

/-- The dictionary that the interpreter keeps under a name of its own. -/
def keptDict (name : String) : M Nat := do
  match ← entry? Machine.systemDict name with
  | some (.dict block) => return block
  | _ =>
    let block ← newDict
    storeEntry Machine.systemDict name (.dict block)
    return block

/-- A dictionary with a few settings. -/
def settingsDict (entries : List (String × Value)) : M Unit := do
  let block ← newDict entries.length
  for (key, value) in entries do storeEntry block key value
  push (.dict block)

/-- Makes everything that is painted disappear until the graphics state is restored. -/
def paintNowhere : M Unit := do
  let step : ClipStep := { id := ← newSerial, path := #[], rule := .nonzero, bounds := { left := 0, low := 0, right := -1, high := -1 } }
  updateGraphics fun g => { g with matrix := {}, clip := [step] }

def device : Array Operator := #[
  calling "eexec" runEncrypted,
  plain "internaldict" do
    if (← popInt) != internalKey then fail "invalidaccess"
    push (.dict (← keptDict " internaldict")),
  plain "setpagedevice" do
    let sizes ← floatsIn (← popDict) "PageSize" #[]
    if let #[width, height] := sizes then
      if (← get).page.isInDocument then
        modify fun s => s.withPage fun page => { page with area := { page.area with right := width * pageUnit, high := height * pageUnit } }
        initGraphics,
  plain "currentpagedevice" do
    let { area, .. } := (← get).page
    let resolution := Value.ofFloat (72 * pageUnit)
    settingsDict [("PageSize", ← newArray #[.ofFloat (area.width / pageUnit), .ofFloat (area.height / pageUnit)]),
      ("HWResolution", ← newArray #[resolution, resolution]), ("ImagingBBox", .null), ("Separations", .bool false),
      ("ProcessColorModel", .name (← intern "DeviceCMYK") false)],
  plain "nulldevice" paintNowhere,
  plain "currentsystemparams" do
    settingsDict [("MaxPatternCache", .int 1000000), ("MaxFormCache", .int 1000000), ("MaxFontCache", .int 1000000), ("ByteOrder", .bool false),
      ("RealFormat", ← newString "IEEE".toUTF8)],
  plain "setsystemparams" (discard popDict),
  plain "currentuserparams" do
    settingsDict [("MaxPatternItem", .int 1000000), ("MaxFormItem", .int 1000000), ("MaxFontItem", .int 1000000)],
  plain "setuserparams" (discard popDict),
  plain "setdevparams" (drop 2),
  plain "currentdevparams" do
    discard pop
    settingsDict [],
  plain "startjob" do
    drop 2
    pushBool false,
  plain "exitserver" (discard pop),
  plain "handleerror" (return),
  plain "setdistillerparams" (discard popDict),
  plain "currentdistillerparams" do settingsDict [("CoreDistVersion", .int 5000)],
  plain "findcolorrendering" do
    discard pop
    push (.name (← intern "DefaultColorRendering") false)
    pushBool false,
  plain "strokepath" outlineStroke,
  calling "uappend" fun run => do appendUserPath run (← pop),
  calling "ufill" fun run => do
    withUserPath run (← pop) do fillPath (← graphics).path .nonzero,
  calling "ueofill" fun run => do
    withUserPath run (← pop) do fillPath (← graphics).path .evenOdd,
  calling "ustroke" fun run => strokeUserPath run strokePath,
  plain "infill" (testFill .nonzero),
  plain "ineofill" (testFill .evenOdd),
  plain "instroke" testStroke,
  calling "inufill" fun run => do withUserPath run (← pop) (testFill .nonzero),
  calling "inueofill" fun run => do withUserPath run (← pop) (testFill .evenOdd),
  calling "inustroke" fun run => strokeUserPath run fun _ _ => testStroke,
  plain "upath" toUserPath,
  plain "ucache" (return),
  plain "setucacheparams" do drop ((← countToMark) + 1),
  plain "ucachestatus" do
    push .mark
    for _ in [0:5] do pushInt 0,
  calling "execform" fun run => do paintForm run (← popDict),
  plain "defineuserobject" do
    let value ← pop
    store (← keptDict " objects") (← keyOf (← pop)) value,
  plain "undefineuserobject" do
    let key ← keyOf (← pop)
    updateDict (← keptDict " objects") fun dict => { dict with entries := dict.entries.erase key },
  calling "execuserobject" fun run => do
    let some value ← find? (← keptDict " objects") (← keyOf (← pop)) | fail "undefined"
    run value]

end Ps

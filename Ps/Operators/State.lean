import Ps.Operators.Control

/-! Operators on coordinates and on the parts of the graphics state that are not colours. -/

namespace Ps

open Pdf (Matrix)

/-! ## Coordinates -/

/-- The operand that is a matrix, if the last one is. -/
def popMatrix? : M (Option Span) := do
  match ← peek with
  | .array span _ =>
    drop
    return some span
  | _ => return none

/-- Changes the current matrix, or else makes one for the array that was given. -/
def changeMatrix (target : Option Span) (change : Matrix) : M Unit := do
  match target with
  | some span =>
    setMatrix span change
    push (.array span false)
  | none => updateGraphics fun g => { g with matrix := change * g.matrix }

def rotation (angle : Float) : Matrix :=
  let cosine := sine (angle + 90)
  let sine := sine angle
  { a := cosine, b := sine, c := -sine, d := cosine }

/-- Maps a point by the current matrix or by one that is given, maybe backwards and maybe without the shift. -/
def mapPoint (isInverse isDistance : Bool) : M Unit := do
  let matrix ← match ← popMatrix? with
    | some span => matrixOf span
    | none => pure (← graphics).matrix
  let y ← popFloat
  let x ← popFloat
  let matrix := if isDistance then { matrix with e := 0, f := 0 } else matrix
  let matrix ← if isInverse then inverseOf matrix else pure matrix
  pushReal (matrix.applyX x y)
  pushReal (matrix.applyY x y)
where
  inverseOf (matrix : Matrix) : M Matrix := do
    let some inverse := matrix.inverse? | fail "undefinedresult"
    return inverse

def coordinates : Array Operator := #[
  plain "matrix" do push (← newArray (matrixValues {})),
  plain "identmatrix" do
    let span ← popArray
    setMatrix span {}
    push (.array span false),
  plain "initmatrix" (modify fun s => s.withPage fun page => { page with graphics := { page.graphics with matrix := page.base } }),
  plain "defaultmatrix" do
    let span ← popArray
    setMatrix span (← get).page.base
    push (.array span false),
  plain "currentmatrix" do
    let span ← popArray
    setMatrix span (← graphics).matrix
    push (.array span false),
  plain "setmatrix" do
    let matrix ← matrixOf (← popArray)
    updateGraphics fun g => { g with matrix },
  plain "concat" do
    let matrix ← matrixOf (← popArray)
    updateGraphics fun g => { g with matrix := matrix * g.matrix },
  plain "concatmatrix" do
    let target ← popArray
    let second ← matrixOf (← popArray)
    let first ← matrixOf (← popArray)
    setMatrix target (first * second)
    push (.array target false),
  plain "invertmatrix" do
    let target ← popArray
    let some inverse := (← matrixOf (← popArray)).inverse? | fail "undefinedresult"
    setMatrix target inverse
    push (.array target false),
  plain "translate" do
    let target ← popMatrix?
    withPair fun x y => changeMatrix target (.translate x y),
  plain "scale" do
    let target ← popMatrix?
    withPair fun x y => changeMatrix target (.scale x y),
  plain "rotate" do
    let target ← popMatrix?
    changeMatrix target (rotation (← popFloat)),
  plain "transform" (mapPoint false false),
  plain "dtransform" (mapPoint false true),
  plain "itransform" (mapPoint true false),
  plain "idtransform" (mapPoint true true)]

/-! ## Saving -/

/-- Goes back to the graphics state of the last `gsave`. Those of a `save` or of a glyph stay on the stack. -/
def restoreGraphics : M Unit := do
  match (← get).page.saved with
  | (.gsave, _) :: _ => popSaved 1
  | (_, saved) :: _ => updateGraphics fun _ => saved
  | [] => return

def restoreAllGraphics : M Unit := do
  popSaved ((← get).page.saved.takeWhile (·.1 == .gsave)).length
  restoreGraphics

/-- What `initgraphics` brings back. -/
def initGraphics : M Unit := modify fun s => s.withPage fun page =>
  let { font, halftone, transfer, .. } := page.graphics
  { page with graphics := { matrix := page.base, font, halftone, transfer } }

/-! ## Lines -/

def updateStroke (change : Stroke → Stroke) : M Unit :=
  updateGraphics fun g => { g with stroke := change g.stroke }

def setDash : M Unit := do
  let phase ← popFloat
  let some dash := (← items (← popArray)).mapM Value.toFloat? | fail "typecheck"
  if dash.size > 1000 then fail "limitcheck"
  if dash.any (· < 0) || (!dash.isEmpty && dash.all (· == 0)) then fail "rangecheck"
  /- Viewers don't agree on what a negative phase means. -/
  let around := dash.foldl (· + ·) 0 * (if dash.size % 2 == 1 then 2 else 1)
  let phase := if phase < 0 && around > 0 then phase - around * (phase / around).floor else phase
  updateStroke ({ · with dash, dashPhase := phase })

/-! ## Mixing

PostScript itself only has paint that hides everything below. These are Ghostscript's operators for the rest of what PDF can do,
and PSTricks and TikZ use them. -/

def updateMixing (change : Mixing → Mixing) : M Unit := updateGraphics fun g => { g with mixing := change g.mixing }

def popShare : M Float := return max 0 (min 1 (← popFloat))

def mixingModes : Array String := #["Normal", "Multiply", "Screen", "Overlay", "Darken", "Lighten", "ColorDodge", "ColorBurn", "HardLight",
  "SoftLight", "Difference", "Exclusion", "Hue", "Saturation", "Color", "Luminosity"]

def setMixingMode : M Unit := do
  let .name name _ ← pop | fail "typecheck"
  let mode ← textOf name
  /- The first name that PDF had for the usual way. -/
  let mode := if mode == "Compatible" then "Normal" else mode
  if !mixingModes.contains mode then fail "rangecheck"
  updateMixing ({ · with mode })

def mixing : Array Operator := #[
  plain ".setopacityalpha" (setBoth false),
  plain ".setshapealpha" (setBoth true),
  plain ".setfillconstantalpha" do
    let fill ← popShare
    updateMixing ({ · with fill }),
  plain ".currentfillconstantalpha" do pushReal (← graphics).mixing.fill,
  plain ".setstrokeconstantalpha" do
    let line ← popShare
    updateMixing ({ · with line }),
  plain ".currentstrokeconstantalpha" do pushReal (← graphics).mixing.line,
  plain ".setalphaisshape" do
    let isShape ← popBool
    updateMixing ({ · with isShape }),
  plain ".currentalphaisshape" do pushBool (← graphics).mixing.isShape,
  plain ".setblendmode" setMixingMode,
  plain ".currentblendmode" do push (.name (← intern (← graphics).mixing.mode) false)]
where
  setBoth (isShape : Bool) : M Unit := do
    let share ← popShare
    updateMixing ({ · with fill := share, line := share, isShape })

/-! ## Settings of a printer -/

/-- A setting that only matters to a printer: what it starts as, and the operators that set and return it. -/
def printerSetting (setter getter : String) (start : M Unit) : Array Operator := #[
  plain setter do
    let value ← pop
    updateGraphics fun g => { g with halftone := (g.halftone.filter (·.1 != setter)).push (setter, value) },
  plain getter do
    match (← graphics).halftone.find? (·.1 == setter) with
    | some (_, value) => push value
    | none => start]

def settings : Array Operator := #[
  plain "gsave" (pushSaved .gsave),
  plain "grestore" restoreGraphics,
  plain "grestoreall" restoreAllGraphics,
  plain "initgraphics" initGraphics,
  plain "gstate" do
    allocate (512 + 40 * (← graphics).path.size)
    push (.graphics (← get).page.kept.size)
    modify fun s => s.withPage fun page => { page with kept := page.kept.push page.graphics },
  plain "currentgstate" do
    let .graphics number ← peek | fail "typecheck"
    allocate (40 * (← graphics).path.size)
    modify fun s => s.withPage fun page => { page with kept := page.kept.setIfInBounds number page.graphics },
  plain "setgstate" do
    let .graphics number ← pop | fail "typecheck"
    modify fun s => s.withPage fun page => { page with graphics := page.kept.getD number page.graphics },
  plain "setlinewidth" do
    let width ← popFloat
    updateStroke ({ · with width := width.abs }),
  plain "currentlinewidth" do pushReal (← graphics).stroke.width,
  plain "setlinecap" do
    let cap ← popNat
    if cap > 2 then fail "rangecheck"
    updateStroke ({ · with cap }),
  plain "currentlinecap" do pushInt (← graphics).stroke.cap,
  plain "setlinejoin" do
    let join ← popNat
    if join > 2 then fail "rangecheck"
    updateStroke ({ · with join }),
  plain "currentlinejoin" do pushInt (← graphics).stroke.join,
  plain "setmiterlimit" do
    let miterLimit ← popFloat
    if miterLimit < 1 then fail "rangecheck"
    updateStroke ({ · with miterLimit }),
  plain "currentmiterlimit" do pushReal (← graphics).stroke.miterLimit,
  plain "setdash" setDash,
  plain "currentdash" do
    let { dash, dashPhase, .. } := (← graphics).stroke
    push (← newArray (dash.map .ofFloat))
    pushReal dashPhase,
  plain "setflat" do
    let flatness ← popFloat
    updateGraphics fun g => { g with flatness := max 0.2 (min 100 flatness) },
  plain "currentflat" do pushReal (← graphics).flatness,
  plain "setstrokeadjust" do
    let strokeAdjust ← popBool
    updateGraphics fun g => { g with strokeAdjust },
  plain "currentstrokeadjust" do pushBool (← graphics).strokeAdjust,
  plain "setscreen" (drop 3),
  plain "currentscreen" do
    pushReal 60
    pushReal 45
    push (.array {} true),
  plain "setcolorscreen" (drop 12),
  plain "currentcolorscreen" do for _ in [0:4] do
    pushReal 60
    pushReal 45
    push (.array {} true)]
  ++ printerSetting "setsmoothness" "currentsmoothness" (pushReal 0.02)
  ++ printerSetting "setoverprint" "currentoverprint" (pushBool false)
  ++ printerSetting "setoverprintmode" "currentoverprintmode" (pushInt 0)
  ++ printerSetting "sethalftone" "currenthalftone" (do push (.dict (← newDict)))
  ++ printerSetting "setblackgeneration" "currentblackgeneration" (push (.array {} true))
  ++ printerSetting "setundercolorremoval" "currentundercolorremoval" (push (.array {} true))
  ++ printerSetting "setcolorrendering" "currentcolorrendering" (do push (.dict (← newDict)))

end Ps

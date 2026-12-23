import Tex.Dvipdfmx.Colors

/-!
# Operators and transformations

Raw operators can stay in effect, and macros count on where the origin is when they do. For `xdvipdfmx` that is one inch from the
left and the top of the paper, or where the innermost `pdf:bcontent` or form started. All operators here that change the graphics
state have it there, so that those which belong together find the same one.
-/

namespace Tex.Dvipdfmx

open Engine (TexM addMark)
open Pdf (Matrix)
open PdfTex (Transform)

/-- Adds operators with their origin where `xdvipdfmx` has it. -/
def addOperators (content : ByteArray) : TexM Unit := do
  let { originX, originY, .. } := (← specials).graphics
  addMark (.literal originX originY content)

/-- Adds operators with their origin at the `\special`. -/
def addHere (content : ByteArray) : SpecialM Unit := do
  let { x, y, .. } ← read
  addMark (.literal x y content)

/-- Adds operators of a document by `add`, unless they only say where a marked text starts or ends. They paint nothing, and Poppler
looks for the words that `/ActualText` gives to such a text in the wrong place if the origin moves there. -/
def addRaw (content : ByteArray) (add : ByteArray → SpecialM Unit) : SpecialM Unit := do
  let text := (Pdf.Syntax.latin1 content).trimAscii
  if text == "EMC" || text.startsWith "/" && ["BDC", "BMC"].any (text.endsWith ·) then addMark (.pageLiteral content) else add content

/-- Keeps the graphics state for `restoreGraphics`. The operators from here on can have their origin elsewhere. -/
def saveGraphics (origin? : Option (Tex.Scaled × Tex.Scaled) := none) : TexM Unit := do
  changeSpecials fun state =>
    let { originX, originY, .. } := state.graphics
    let (originX, originY) := origin?.getD (originX, originY)
    { state with savedGraphics := state.graphics :: state.savedGraphics, graphics := { state.graphics with originX, originY } }
  addOperators "q".toUTF8

/-- Goes back to the graphics state before the latest `saveGraphics`, but with the colours that are in effect now. -/
def restoreGraphics : TexM Unit := do
  match (← specials).savedGraphics with
  | [] => warn "Too many grestores."
  | graphics :: savedGraphics =>
    addOperators "Q".toUTF8
    changeSpecials ({ · with graphics, savedGraphics })
    showColors

/-- The six numbers of a matrix, and the operator for it. -/
def matrixOperator (matrix : Matrix) : ByteArray :=
  let { a, b, c, d, e, f } := matrix
  let write (places : Nat) (out : ByteArray) (value : Float) : ByteArray :=
    (Pdf.Serialize.object (real value places) out).push 32
  [e, f].foldl (write 3) ([a, b, c, d].foldl (write 5) .empty) ++ "cm".toUTF8

/-- Transforms the page around the place of the `\special`. -/
def transform (matrix : Matrix) : SpecialM Unit := do
  let { x, y, .. } ← read
  let { originX, originY, .. } := (← specials).graphics
  let right ← toPoints (x - originX)
  let above ← toPoints (originY - y)
  addOperators (matrixOperator (Matrix.translate (-right) (-above) * matrix * Matrix.translate right above))
  let { a, b, c, d, e, f } := matrix
  let h := Float.ofInt x
  let v := Float.ofInt y
  let here : Transform := {
    a, b := -b, c := -c, d
    e := h - a * h + c * v + Float.ofInt (← toScaled e), f := v + b * h - d * v - Float.ofInt (← toScaled f) }
  changeSpecials fun state => { state with
    graphics := { state.graphics with transform? := some (state.graphics.transform?.elim here here.andThen) } }

/-! ## Commands -/

/-- Carries out `pdf:btrans`. -/
def beginTransform : SpecialM Unit := do
  let { across, up, matrix, .. } ← readPlacement
  saveGraphics
  transform (Matrix.scale across up * matrix)

/-- Carries out `pdf:literal`, with the origin of the operators at the `\special` unless it says `direct`. -/
def doLiteral : SpecialM Unit := do
  let mode? ← readKeyword? ["direct", "reverse"]
  skipBlanks
  addRaw (← rest) fun content => if mode? == some "direct" then addOperators content else addHere content

/-- Carries out `pdf:content`, whose operators change nothing for what comes after them. -/
def doContent : SpecialM Unit := do
  skipBlanks
  addRaw (← rest) fun content => addHere ("q ".toUTF8 ++ content ++ " Q".toUTF8)

/-- Carries out `pdf:code`. -/
def doCode : SpecialM Unit := do
  skipBlanks
  addRaw (← rest) fun content => addOperators content

/-- Carries out `pdf:bcontent`, after which operators have their origin at its place. -/
def beginContent : SpecialM Unit := do
  let { x, y, .. } ← read
  saveGraphics (some (x, y))

/-! ## Stacks of operators -/

private def OperatorStack.show (stack : OperatorStack) : SpecialM Unit := do
  if stack.current.isEmpty then return
  if stack.isDirect then addOperators stack.current else addHere stack.current

/-- Carries out `pdfcolorstackinit`. -/
def makeStack : SpecialM Unit := do
  let number := (← readFloat).toUInt64.toNat
  let isForPages ← readKeyword "page"
  let isDirect ← readKeyword "direct"
  let current ← if (← nextByte) == 0 then pure .empty else readString
  let stack : OperatorStack := { current, isDirect, isForPages }
  changeSpecials fun state => { state with stacks := state.stacks.insert number stack }
  stack.show

/-- Carries out `pdfcolorstack`. -/
def useStack : SpecialM Unit := do
  let number := (← readFloat).toUInt64.toNat
  let some stack := (← specials).stacks[number]? | throw s!"Stack ID={number} not properly initialized?"
  let { current, saved, .. } := stack
  let stack ← match ← readWord with
    | "push" => pure { stack with current := ← readString, saved := current :: saved }
    | "set" => pure { stack with current := ← readString }
    | "current" => pure stack
    | "pop" => match saved with
      | current :: saved => pure { stack with current, saved }
      | [] => throw "Stack underflow"
    | command => throw s!"Unknown color stack action: {command}"
  changeSpecials fun state => { state with stacks := state.stacks.insert number stack }
  stack.show

/-! ## Pages -/

/-- Starts a page with the colours that are in effect. -/
def startGraphics (x y : Tex.Scaled) : TexM Unit := do
  changeSpecials ({ · with graphics := { originX := x, originY := y }, savedGraphics := [] })
  if (← specials).colors != {} then showColors
  for (_, { current, isForPages, .. }) in (← specials).stacks.toArray.qsort (·.1 < ·.1) do
    if isForPages && !current.isEmpty then addOperators current

/-- Ends what is still open at the end of a page or form. -/
partial def endGraphics : TexM Unit := do
  if (← specials).savedGraphics.isEmpty then return
  warn "Closing pending transformations at end of page/XObject."
  close
where
  close : TexM Unit := do
    if let _ :: rest := (← specials).savedGraphics then
      addOperators "Q".toUTF8
      changeSpecials fun state => { state with graphics := state.savedGraphics.headD {}, savedGraphics := rest }
      close

end Tex.Dvipdfmx

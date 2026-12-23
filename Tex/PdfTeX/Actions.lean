import Tex.PdfTeX.Arguments

/-!
# Links' actions

`\pdfstartlink`, `\pdfoutline` and the `openaction` of `\pdfcatalog` say in the same way what a click does.
-/

/-- What a destination is called in messages. -/
def Tex.PdfTex.Target.describe : Target → String
  | .name text => s!"name\{{Engine.decode text}}"
  | .number n => s!"num{n}"
  | .page n _ => s!"Page {n + 1}"

namespace Tex.Engine

/-- Reads the first of these keywords that comes next, and returns its position among them. -/
def scanKeywords (keywords : List String) : TexM (Option Nat) := go keywords 0
where
  go : List String → Nat → TexM (Option Nat)
    | [], _ => return none
    | keyword :: rest, k => do if ← scanKeyword keyword then return some k else go rest (k + 1)

/-- Reads a token list in braces, and returns it. It is expanded unless `isLate`. -/
def scanTokenList (isLate : Bool := false) : Proc Pointer := proc do
  discard (scanToks false !isLate)
  defRef.get

/-- Reads a positive number that identifies a `what`. -/
def scanPositive (what : String) : Proc Int32 := proc do
  scanInt
  let n ← curVal.get
  if n > 0 then return n
  pdfError "ext1" s!"{what} must be positive"
  return 1

/-- Reads the name or number of a destination or thread. Returns whether it is a name, and its token list or value. A
destination in another file cannot have a number. -/
def scanIdentifier (isOutside : Bool := false) : TexM (Bool × Int32) := do
  match ← scanKeywords ["name", "num"] with
  | some 0 => return (true, ← scanTokenList)
  | some _ =>
    if isOutside then pdfError "ext1" "`goto' option cannot be used with both `file' and `num'"
    return (false, ← scanPositive "num identifier")
  | none =>
    pdfError "ext1" "identifier type missing"
    return (false, 1)

/-- Reads what a click does, and returns a node that says it. -/
def newAction : Proc Pointer := proc do
  let p ← getNode actionNodeSize
  for k in upTo 0 (actionNodeSize - 1) do
    setLeft (p + k) 0
    setRight (p + k) 0
  let kind? ← scanKeywords ["user", "goto", "thread"]
  if kind?.isNone then pdfError "ext1" "action type missing"
  if kind? == some 0 then
    setActionKind p actionUser
    setActionText p (← scanTokenList)
    return p
  setActionKind p (if kind? == some 2 then actionThread else actionGoto)
  if ← scanKeyword "file" then setActionFile p (← scanTokenList)
  if ← scanKeyword "struct" then
    if kind? != some 1 then pdfError "ext1" "only GoTo action can be used with `struct'"
    let (isText, element) ← if (← actionFile p) != null then pure (true, ← scanTokenList) else scanIdentifier
    setActionElement p element
    setActionElementKind p (if isText then 1 else 2)
  if ← if kind? == some 1 then scanKeyword "page" else pure false then
    setActionKind p actionPage
    setActionId p (← scanPositive "page number")
    setActionText p (← scanTokenList)
  else
    let (isName, id) ← scanIdentifier (kind? == some 1 && (← actionFile p) != null)
    setActionIsName p (if isName then 1 else 0)
    setActionId p id
  if let some k ← scanKeywords ["newwindow", "nonewwindow"] then
    scanOptionalSpace
    setActionWindow p (Int32.ofNat k + 1)
    if (← actionFile p) == null then
      pdfError "ext1" "`newwindow'/`nonewwindow' must be used with `goto' and `file' option"
  return p

/-- The destination or thread that `scanIdentifier` read. -/
def targetOf (isName : Bool) (id : Int32) : TexM PdfTex.Target := do
  if isName then return .name (← textOf id) else return .number id.toNatClampNeg

/-- What the action node `p` says after `struct`, as it stands in the PDF. -/
private def elementOf (p : Pointer) : TexM ByteArray := do
  let kind ← actionElementKind p
  if kind == 0 then return .empty
  if (← actionFile p) != null then return ← textOf (← actionElement p)
  let target ← targetOf (kind == 1) (← actionElement p)
  return s!"{← elementObject target.describe} 0 R".toUTF8

/-- What an action node says. -/
def actionOf (p : Pointer) : TexM PdfTex.Action := do
  let kind ← actionKind p
  if kind == actionUser then return .user (← textOf (← actionText p))
  let file? ← if (← actionFile p) == null then pure none else some <$> textOf (← actionFile p)
  let id ← actionId p
  let window ← actionWindow p
  let newWindow? := if window == 0 then none else some (window == 1)
  let element ← elementOf p
  if kind == actionPage then
    return .goto (.page (id.toNatClampNeg - 1) (← textOf (← actionText p))) file? newWindow? element
  let isName := (← actionIsName p) == 1
  if kind == actionThread then
    let title ← if isName then textOf id else pure (toString id).toUTF8
    let file := file?.elim "".toUTF8 fun file => " /F (".toUTF8 ++ file ++ ")".toUTF8
    return .user ("<< /S /Thread".toUTF8 ++ file ++ " /D (".toUTF8 ++ title ++ ") >>".toUTF8)
  return .goto (← targetOf isName id) file? newWindow? element

/-- Reads what a click does. -/
def readAction : TexM PdfTex.Action := do
  let p ← newAction
  let action ← actionOf p
  releaseAction p
  return action

end Tex.Engine

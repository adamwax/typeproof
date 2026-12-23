import Tex.PdfTeX.Arguments

/-!
# What is settled once something has been written

The first page or object settles whether the output is a PDF, which version of PDF it has, and whether it is only a draft.
A job that changes these parameters later ends when it wants to write the next page, or the next object if it is about the
version.
-/

namespace Tex.Engine

/-- Reports that `parameter` is out of its `range`, and gives it the `value` that it has by default. -/
private def correct (parameter : Param) (name range : String) (value : Int32) : Proc Unit := proc do
  printErr s!"pdfTeX error (invalid {name})"
  printLn
  help #[s!"The {name} must be {range}.", s!"I changed this to {value}."]
  intError (← parameter.get)
  parameter.set value

/-- Settles what the output is, if nothing has been written yet. -/
def settleOutput : Proc Unit := proc do
  if (← pdfState).settled?.isSome then return
  let output ← pdfOutput.get
  let draftMode ← pdfDraftMode.get
  isPdfOutput.set (output > 0 || (← isXeTeX.get))
  if output > 0 then
    if (← pdfMajorVersion.get) < 1 then correct pdfMajorVersion "pdfmajorversion" "1 or greater" 1
    if !((0 : Int32) <= (← pdfMinorVersion.get) && (← pdfMinorVersion.get) <= 9) then
      correct pdfMinorVersion "pdfminorversion" "between 0 and 9" 4
  let majorVersion ← pdfMajorVersion.get
  let minorVersion ← pdfMinorVersion.get
  let level ← pdfObjCompressLevel.get
  let resolution ← pdfPkResolution.get
  let mode ← parameterText (← pdfPkMode.get)
  if output > 0 && level > 0 && majorVersion == 1 && minorVersion < 5 then
    warnAbout "Object streams"
      "\\pdfobjcompresslevel > 0 requires PDF-1.5 or greater. Object streams disabled now."
  changePdfState fun state => { state with
    settled? := some { output, draftMode, majorVersion, minorVersion }
    extras.majorVersion := majorVersion.toNatClampNeg
    extras.minorVersion := minorVersion.toNatClampNeg
    extras.objectCompressLevel := level.toNatClampNeg
    extras.bitmapResolution := (max 72 (min 8000 resolution)).toNatClampNeg
    extras.bitmapMode := decode mode }

/-- Ends the job if the next page would go elsewhere than what has been written. -/
def checkOutput : Proc Unit := proc do
  settleOutput
  let some { output, draftMode, .. } := (← pdfState).settled? | return
  for (parameter, value, name) in [(pdfOutput, output, "pdfoutput"), (pdfDraftMode, draftMode, "pdfdraftmode")] do
    if (← parameter.get) != value then
      pdfError "setup" s!"\\{name} can only be changed before anything is written to the output"

/-- Ends the job if the version of PDF has changed since something was written to one. -/
def checkVersion : Proc Unit := proc do
  settleOutput
  let some { output, majorVersion, minorVersion, .. } := (← pdfState).settled? | return
  if output > 0 && ((← pdfMajorVersion.get) != majorVersion || (← pdfMinorVersion.get) != minorVersion) then
    pdfError "setup" "PDF version cannot be changed after data is written to the PDF file"

end Tex.Engine

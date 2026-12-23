import Tex.Engine.FileNames
import Tex.XeTeX.Words

/-!
# Opening OpenType fonts

XeTeX takes the name of a font for that of an OpenType font, too. TeX's tables have only the size and the parameters of such a
font. Everything else about it is in `XeTex.State`.
-/

namespace Tex.Engine

open Font.OpenType (Library OpenedFont)

/-- Says in the transcript which font the job asked for, or what it got, if `\XeTeXtracingfonts` is positive. -/
def traceFont (message : TexM Unit) : TexM Unit := do
  if (← xeTeXTracingFonts.get) > 0 then
    beginDiagnostic
    message
    endDiagnostic false

/-- Says in the transcript which file a font came from. -/
def traceFontFile (file : String) : TexM Unit := traceFont do
  let path := (← ((← env).files.pathInTexLive file).toBaseIO).toOption.getD file
  printNl s!" -> {path}"

/-- Tells the author something about a font that isn't here, but only once. -/
private def warn (notice : String) : TexM Unit := do
  if (← xeTeXState).notices.contains notice then return
  changeXeTeXState fun state => { state with notices := state.notices.push notice }
  beginDiagnostic
  printNl s!"leantex Warning: {notice}."
  endDiagnostic true

/-- Opens an OpenType font. A negative size is a part of the one that the font is made for, in thousandths. If `isExact` holds, no other
font takes the place of one that isn't here. -/
def openFont? (name : String) (size : Scaled) (isExact : Bool) : TexM (Option OpenedFont) := do
  let library ← match (← xeTeXState).library? with
    | some library => pure library
    | none => do
      let .ok library ← (Library.make (← env).files).toBaseIO | return none
      changeXeTeXState ({ · with library? := some library })
      pure library
  let opened ← match ← (library.open? name size.toInt isExact).toBaseIO with
    | .ok (some opened) => pure opened
    | .ok none => return none
    | .error error =>
      unless isExact do warn (toString error)
      return none
  traceFontFile opened.file
  for complaint in opened.complaints do
    beginDiagnostic
    for line in complaint.splitOn "\n" do printNl line
    endDiagnostic false
  if let some substitution := opened.substitution? then warn substitution
  return opened

/-- The face of an OpenType font for texts in a script. -/
def faceFor (opened : OpenedFont) (script : Font.OpenType.Tag) : TexM Font.OpenType.Face := do
  let some library := (← xeTeXState).library? | return opened.font.face
  return (← (library.faceFor opened script).toBaseIO).toOption.getD opened.font.face

end Tex.Engine

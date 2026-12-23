import Svg.Convert

/-!
# The program `inkscape`

The package `svg` runs it for every drawing, and some documents do so themselves. It knows the options of version 1 and of those
before.
-/

namespace Svg.Inkscape

open Tex (FileAccess standardOutput)

/-- What a command asks for. -/
private structure Order where
  drawings : Array String := #[]
  /-- The files to write, and the kinds of files to write if their names don't say it. -/
  outputs : Array String := #[]
  kinds : List String := []
  isCropped : Bool := false
  hasLatex : Bool := false
  asksVersion : Bool := false
  /-- Options that would change the picture in a way that is not there. -/
  unknown : Array String := #[]

/-- What the options are called that have one letter. -/
private def letters : List (Char × String) := [
  ('o', "export-filename"), ('f', "file"), ('A', "export-pdf"), ('E', "export-eps"), ('P', "export-ps"), ('e', "export-png"),
  ('D', "export-area-drawing"), ('C', "export-area-page"), ('d', "export-dpi"), ('a', "export-area"), ('i', "export-id"),
  ('w', "export-width"), ('h', "export-height"), ('b', "export-background"), ('y', "export-background-opacity"), ('V', "version")]

/-- The options that have a value, which can be the next argument. -/
private def valued : List String := [
  "export-filename", "file", "export-pdf", "export-eps", "export-ps", "export-png", "export-type", "export-dpi", "export-area",
  "export-id", "export-width", "export-height", "export-background", "export-background-opacity", "export-margin",
  "export-ps-level", "export-pdf-version", "export-page", "actions", "pages"]

/-- Takes an option. Those that change nothing here are left out, such as the resolution, since everything stays a drawing. -/
private def Order.take (order : Order) (name value : String) : Order :=
  match name with
  | "file" => { order with drawings := order.drawings.push value }
  | "export-filename" | "export-pdf" | "export-eps" | "export-ps" | "export-png" =>
    { order with outputs := order.outputs.push value }
  | "export-type" => { order with kinds := (value.splitOn ",").map (·.trimAscii.toString.toLower) }
  | "export-area-drawing" => { order with isCropped := true }
  | "export-area-page" => { order with isCropped := false }
  | "export-latex" => { order with hasLatex := true }
  | "version" => { order with asksVersion := true }
  | "export-area" | "export-id" | "export-width" | "export-height" | "export-background" | "export-margin" | "export-page"
  | "actions" => { order with unknown := order.unknown.push name }
  | _ => order

/-- Takes options that have one letter each. The last one can have its value behind it. -/
private def Order.takeLetters (order : Order) : List Char → List String → Order × List String
  | [], rest => (order, rest)
  | letter :: more, rest =>
    let name := (letters.lookup letter).getD ""
    if valued.contains name then
      match more, rest with
      | [], value :: rest => (order.take name value, rest)
      | _, _ => (order.take name (String.ofList more), rest)
    else (order.take name "").takeLetters more rest

private partial def Order.takeAll (order : Order) : List String → Order
  | [] => order
  | argument :: rest =>
    match argument.dropPrefix? "--" with
    | some option =>
      match option.toString.splitOn "=" with
      | name :: first :: more => (order.take name ("=".intercalate (first :: more))).takeAll rest
      | _ => match valued.contains option.toString, rest with
        | true, value :: rest => (order.take option.toString value).takeAll rest
        | _, _ => (order.take option.toString "").takeAll rest
    | none =>
      if argument.startsWith "-" && argument.length > 1 then
        let (order, rest) := order.takeLetters (argument.toList.drop 1) rest
        order.takeAll rest
      else { order with drawings := order.drawings.push argument }.takeAll rest

/-- The kinds of files that a picture can be in. All of them get a PDF, which our TeX knows by its contents. -/
private def kinds : List String := ["pdf", "eps", "ps", "png"]

/-- The files to write for a drawing. Without a name, they are beside it. -/
private def Order.outputsFor (order : Order) (drawing : String) : Array String :=
  let named (path kind : String) : String := ((System.FilePath.mk path).withExtension kind).toString
  if order.kinds.isEmpty then order.outputs
  else
    let places := if order.outputs.isEmpty then #[drawing] else order.outputs
    order.kinds.toArray.flatMap fun kind => places.map (named · kind)

/-- Converts one drawing. Returns why that fails. -/
private def run (files : FileAccess) (order : Order) (drawing : String) : IO (Array String) := do
  let outputs := order.outputsFor drawing
  if outputs.isEmpty then return #["inkscape needs the name of a file to write, as in --export-filename=drawing.pdf"]
  let fails (reason : String) : Array String := #[s!"{drawing} was not converted to PDF: {reason}"]
  let some file ← files.read drawing | return fails "there is no such file"
  outputs.flatMapM fun output => do
    let path := System.FilePath.mk output
    let kind := (path.extension.getD "pdf").toLower
    unless kinds.contains kind do return #[s!"inkscape cannot write {output} here, only {", ".intercalate kinds}"]
    let { isCropped, hasLatex, .. } := order
    let { pdf, latex } ← match ← convert files drawing file { isCropped, hasLatex, hasPages := kind == "pdf" } with
      | .ok converted => pure converted
      | .error reason => return fails reason
    /- The package `svg` thinks that the author has changed the texts if they are newer than the PDF. -/
    if hasLatex then files.write s!"{output}_tex" (latex (path.fileName.getD output)).toUTF8
    files.write (if output == "-" then standardOutput else output) pdf
    return #[]

end Inkscape

open Tex (FileAccess Program standardOutput)

/-- Converts drawings as Inkscape does if one runs it with a command. -/
def inkscape : Program := fun files arguments => do
  let order := ({} : Inkscape.Order).takeAll arguments
  if order.asksVersion then
    files.write standardOutput "Inkscape 1.2 (Typeproof)\n".toUTF8
    return none
  let unknown := order.unknown.map (s!"inkscape has no option --{·} here")
  let complaints ←
    if order.drawings.isEmpty then pure #["inkscape needs the name of a drawing"]
    else order.drawings.flatMapM (Inkscape.run files order)
  let complaints := (unknown ++ complaints).toList.eraseDups
  return if complaints.isEmpty then none else some ("\n".intercalate (complaints.map (s!"leantex Warning: {·}.")))

/-- Whether the PDF of a drawing would be another one by now, because a font or an image for it is new, has changed or is gone. -/
private def isOutdated (files : FileAccess) (path : String) : IO Bool := do
  unless (System.FilePath.mk path).extension.any (Inkscape.kinds.contains ·.toLower) do return false
  let some made ← files.modified path | return false
  let some file ← files.read path | return false
  let some { found, missing, endings } := (Pdf.File.ofBytes file).toOption.bind Pdf.Embed.ingredients? | return false
  if ← missing.anyM fun name => return (← files.modified name).isSome then return true
  if ← found.anyM fun name => return (← files.modified name).all (made ≤ ·) then return true
  return (← files.ownFiles endings.toList).any (!found.contains ·)

/-- Hides how old a PDF of a drawing is if it is out of date, and the texts for LaTeX beside it. The package `svg` only compares its
age with that of the drawing. -/
def hidingOutdated (files : FileAccess) : FileAccess := { files with
  modified := fun name => do
    if ← isOutdated files (name.dropSuffix "_tex").copy then return none
    files.modified name }

/-- Whether a file is the package `svg`, which only runs Inkscape if there is a shell. -/
def asksForInkscape (name : String) : Bool := (name.splitOn "/").getLast? == some "svg.sty"

end Svg

import Font.Gf
import Mf.Run
import Std.Data.HashMap

/-!
# Making fonts

Some fonts only have a source for Metafont. TeX Live makes their metrics and their pictures when a document needs them, with
the scripts `mktextfm`, `mktexpk` and `mktexmf`. Thomas Esser wrote these, the first two with Karl Berry and Olaf Weber, and
they are in the public domain. Here fonts are made in the same way.
-/

namespace Mf

open Tex

/-- A file that Metafont has made for a font. -/
structure Made where
  bytes : ByteArray
  /-- An error in the source of the font. -/
  error? : Option String := none

/-- What it takes to make fonts. -/
structure Foundry where
  files : FileAccess
  /-- It says what time it is for the fonts. -/
  config : Config := {}
  /-- What has been made so far, by the paths of the files. -/
  made : IO.Ref (Std.HashMap String Made)

namespace Foundry

/-- A foundry that has not made anything yet. -/
def new (files : FileAccess) (config : Config := {}) : IO Foundry := return { files, config, made := ← IO.mkRef {} }

/-- Returns what makes the foundry forget all that it makes from now on. -/
def remember (foundry : Foundry) : BaseIO (BaseIO Unit) := return foundry.made.set (← foundry.made.get)

/-! ## Sources -/

/-- Whether the first letters of a name are each in one of these texts. -/
private def startsLike (name : String) (letters : List String) : Bool :=
  let name := name.toList
  letters.length ≤ name.length && (letters.zip name).all fun (choice, letter) => choice.contains letter

/-- The size that ends the name of a font. It is in points, or in hundredths of a point if it has four or five digits. The
sizes that `\magstep` gives are rounded in the names. -/
private def sizeOf (digits : String) : String :=
  match digits with
  | "11" => "10.95"
  | "14" => "14.4"
  | "17" => "17.28"
  | "20" => "20.74"
  | "25" => "24.88"
  | "30" => "29.86"
  | "36" => "35.83"
  | _ => if digits.length == 4 || digits.length == 5 then s!"{digits.dropEnd 2}.{digits.takeEnd 2}" else digits

/-- The source of a font for one size, if there is one for all sizes. As `mktexmf` knows, some families of fonts have ways of
their own to choose a size. -/
private def sourceOfSize? (files : FileAccess) (name : String) : IO (Option String) := do
  let family := (name.dropEndWhile Char.isDigit).copy
  let digits := (name.drop family.length).copy
  if digits.isEmpty then return none
  let is := startsLike name
  let plain (file : String) := (file, s!"design_size := {sizeOf digits};\ninput {file};\n")
  let generated (base : String) :=
    (family, s!"if unknown {base}: input {base} fi;\ngensize:={sizeOf digits};\ngenerate {family};\n")
  let own :=
    if is ["et", "c"] then generated "exbase"
    else if is ["d", "c"] then generated "dxbase"
    else if ["cs", "lcsss", "icscsc", "icstt", "ilcsss"].any (name.startsWith ·) then ("cscode", "input cscode\nuse_driver;\n")
    else if is ["w", "n", "bcdfirstuv"] || is ["r", "x", "bcdfiorstuvx", "bcfhilmostx"] || is ["l", "abcdhl", "bcdfiorstuvx"] then
      (s!"{name.take 2}codes", "input fikparm;\n")
    else if is ["g", "lmorst", "bijmtwx", "cilnoru"] then (family, "input cbgreek;\n")
    else plain family
  let found? ← [plain s!"b-{family}", own].findM? fun (file, _) => return (← files.read s!"{file}.mf").isSome
  return found?.map (·.2)

/-- The source of a font. -/
private def source? (foundry : Foundry) (name : String) : IO (Option ByteArray) := do
  if let some source ← foundry.files.read s!"{name}.mf" then return some source
  return (← sourceOfSize? foundry.files name).map String.toUTF8

/-- Whether there is a file with this name, and it belongs to the project. -/
private def isOwn (foundry : Foundry) (file : String) : IO Bool :=
  return (← foundry.files.read file).isSome && (← foundry.files.pathInTexLive file).startsWith "./"

/-! ## Running Metafont -/

/-- Runs Metafont with one line of input, from a base or from nothing. Returns the files that it has written, and whether it
has read any of the project. -/
private def run (foundry : Foundry) (base? : Option ByteArray) (line : String) : IO (Std.HashMap String ByteArray × Bool) := do
  let written ← IO.mkRef {}
  let usesProject ← IO.mkRef false
  let read (name : String) : IO (Option ByteArray) := do
    if ← foundry.isOwn name then usesProject.set true
    match name.dropSuffix? ".mf" with
    | some font => foundry.source? font.copy
    | none => foundry.files.read name
  let job : Job := {
    config := { foundry.config with isInimf := base?.isNone }
    files := { read, write := fun name bytes => written.modify (·.insert name bytes) }
    terminal := { write := fun _ => return, readLine := return none }
    base?, firstLine? := some line.toUTF8 }
  discard job.run
  return (← written.get, ← usesProject.get)

/-- What every font starts from: the definitions that come with Metafont, and those for printers. -/
private def base? (foundry : Foundry) : IO (Option ByteArray) := do
  let name := "mf.base"
  if let some known := (← foundry.made.get)[name]? then return some known.bytes
  let some bytes := (← foundry.run none "\\input mf.ini").1[name]? | return none
  foundry.made.modify (·.insert name { bytes })
  return some bytes

/-- The first error in a transcript, apart from those with which TeX Live takes a font all the same. -/
private def firstError? (transcript : String) : Option String := do
  let harmless := ["! Strange path", "! bad pos.", "! angle(0,0) is taken as zero."]
  let rest := (transcript.splitOn "\n").dropWhile fun line => !line.startsWith "! " || harmless.any (line.startsWith ·)
  let error ← rest.head?
  let place := (rest.find? (·.startsWith "l.")).elim "" fun line => s!" in line {(line.drop 2).takeWhile Char.isDigit}"
  return s!"{(error.drop 2).dropEndWhile (· == '.')}{place}"

/-! ## Fonts -/

private def pathOfMetrics (name : String) : String := s!"fonts/{name}.tfm"

private def pathOfPictures (name mode : String) (density : Nat) : String := s!"fonts/{mode}/{name}.{density}.gf"

/-- Makes the metrics of a font, and its pictures for a printer that Metafont calls `mode`. The printer has `resolution` pixels
per inch, and the pictures have as many as `density` says. All of that stays in the output folder for the next job, unless it
depends on files of the project, which can change. -/
private def make (foundry : Foundry) (name mode : String) (resolution density : Nat) : IO Unit := do
  let some base ← foundry.base? | return
  -- Metafont has no numbers from 4096 on, but it can add up to them.
  let unit := if resolution ≤ 4000 then toString resolution else s!"(4000+{resolution - 4000})"
  let magnification := s!"{density / resolution}+{density % resolution}/{unit}"
  let (files, usesProject) ← foundry.run (some base) s!"\\mode:={mode}; mag:={magnification}; nonstopmode; input {name}"
  let error? := files[s!"{name}.log"]?.bind fun transcript => firstError? (decode transcript)
  for (file, path) in [(s!"{name}.tfm", pathOfMetrics name), (s!"{name}.{density}gf", pathOfPictures name mode density)] do
    let some bytes := files[file]? | continue
    foundry.made.modify (·.insert path { bytes, error? })
    if !usesProject && error?.isNone then discard (foundry.files.write path bytes).toBaseIO

/-- Finds a file that has been made for a font, in this job or in an earlier one. If that was stopped, the file may not be
whole. -/
private def find? (foundry : Foundry) (name path : String) (isWhole : ByteArray → Bool) : IO (Option Made) := do
  if let some made := (← foundry.made.get)[path]? then return some made
  if ← foundry.isOwn s!"{name}.mf" then return none
  return ((← foundry.files.read path).filter isWhole).map ({ bytes := · })

/-- What TeX Live has its fonts made for, unless a document asks for another printer. -/
private def usual : String × Nat := ("ljfour", 600)

/-- What Metafont calls the printer that TeX Live chooses for so many pixels per inch. -/
private def mode? : Nat → Option String
  | 85 => "sun"
  | 100 => "nextscrn"
  | 180 => "toshiba"
  | 300 => "cx"
  | 360 => "epstylus"
  | 400 => "nexthi"
  | 600 => "ljfour"
  | 720 => "epscszz"
  | 1200 => "ultre"
  | 1270 => "linoone"
  | 8000 => "dpdfezzz"
  | _ => none

/-- Reads files, and the metrics of fonts that only have a source as if they were in a file, too. -/
def access (foundry : Foundry) : FileAccess :=
  let make (file : String) : IO (Option ByteArray) := do
    let some name := (file.dropSuffix? ".tfm").map (·.copy) | return none
    if (← foundry.source? name).isNone then return none
    let find? := foundry.find? name (pathOfMetrics name) (Font.Metrics.parse · |>.isOk)
    if (← find?).isNone then foundry.make name usual.1 usual.2 usual.2
    return (← find?).map (·.bytes)
  { foundry.files with
    read := fun file => do if let some bytes ← foundry.files.read file then return some bytes else make file
    size := fun file => do
      if let some size ← foundry.files.size file then return some size else return (← make file).map (·.size) }

/-- How many pixels per inch pdfTeX asks for in a font for text of a size. If a magnification by 1.2, its square root, or a
power of them gives one pixel more or less, it takes that. -/
private def densityOf (resolution : Nat) (metrics : Font.Metrics) (size : Int) : Nat :=
  let density := ((2 * resolution * 16 * size + metrics.designSize) / (2 * metrics.designSize)).toNat
  let steps := (List.range 40).flatMap fun step =>
    let scale := (1.2 : Float).pow (step.toFloat / 2)
    [resolution.toFloat * scale, resolution.toFloat / scale].map (·.round.toUInt64.toNat)
  (steps.find? fun step => step ≤ density + 1 && density ≤ step + 1).getD density

/-- The pictures of a font for text of a size in scaled points, or a reason why there are none. A font without a source has
neither. The document says how many pixels an inch has, and it can name the printer. -/
def bitmaps? (foundry : Foundry) (resolution : Nat) (mode name : String) (metrics : Font.Metrics) (size : Int) :
    IO (Option (Except String Font.BitmapFont)) := do
  if (← foundry.source? name).isNone then return none
  let density := densityOf resolution metrics size
  for mode in (if mode.isEmpty then [] else [mode]) ++ (mode? resolution).toList do
    let find? := foundry.find? name (pathOfPictures name mode density) (Font.Gf.parse · |>.isOk)
    if (← find?).isNone then foundry.make name mode resolution density
    if let some { bytes, error? } ← find? then
      return some <| (Font.Gf.parse bytes).map fun pictures =>
        { metrics, size, resolution, pictures, complaint? := error?.map (s!"the source of the font {name} has an error: {·}") }
  return some (.error s!"Metafont makes no pictures of the font {name} with {density} pixels per inch")

end Foundry

end Mf

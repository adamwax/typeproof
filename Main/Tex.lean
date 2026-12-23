import Dvips.Press
import Index.Run
import Mf.Foundry
import Pdf.LostLetters
import Pdf.OnePage
import Pdf.Sources
import Pdf.Write
import Ps.Convert
import Pygments.Minted
import Pygments.Pygmentize
import Svg.Inkscape
import Tex.Commands
import Tex.Engine.Rerun
import Tex.Kpsewhich
import Tex.Project
import Tex.Repstopdf
import Tex.Stay

/-! The `leantex` command, which runs TeX once on the root file of a project. -/

open Tex

def usage : String :=
  "Usage: leantex --input DIR --output DIR --texmf DIR... --format FILE ROOT\n\
   Typeset ROOT, a file in the input folder, and write the results to the output folder.\n\
   \n\
   leantex --initex --input DIR --output DIR --texmf DIR... ROOT\n\
   Start without a format, so that ROOT can define one and end with \\dump.\n\
   \n\
   The engine is XeTeX if the name of the format or, without one, of ROOT has `xetex` or `xelatex` in it.\n\
   \n\
   Either way, --utc-offset MINUTES tells how far the clock is ahead of UTC, for \\today and the dates in the PDF.\n\
   With --search FOLDER, files can be in that folder of the project, too, and with FOLDER// in all folders in it. With\n\
   --before CODE, TeX reads that before ROOT.\n\
   With --dvi, the pages go to a DVI file, as with the program `latex`. In the PDF, their specials do what they do in\n\
   the program `dvips`, so documents can draw with PostScript.\n\
   With --synctex, a file for PDF viewers says from which line of the source everything on the pages comes. With\n\
   --sources, a file for the browser client says it for each letter, and ROOT.origins for each \\write to a file.\n\
   With --ask, the name of each missing file goes to the standard error, as `missing: NAME`. A line on the standard\n\
   input has to answer it, with `installed` if the file is in a TeX tree now. With --progress, a line `page: NUMBER`\n\
   goes there after each page. With --seconds N, the job ends after that time, and the exit code is 124.\n\
   \n\
   With --stay, leantex waits for orders on the standard input, as Tex/Orders.lean describes them, and starts each pass\n\
   from what it knows of those before. With --states N, what is different between them can take N MB of memory. With\n\
   --same, a page of its own leaves out the data of fonts and pictures that are in the last whole PDF, too, and only\n\
   names it."

structure Options where
  input : String := ""
  output : String := ""
  trees : List String := []
  search : List String := []
  format? : Option String := none
  isInitex : Bool := false
  utcOffset : Int := 0
  asks : Bool := false
  tellsProgress : Bool := false
  writesDvi : Bool := false
  writesSynctex : Bool := false
  marksSources : Bool := false
  /-- What TeX reads first. -/
  opening : String := ""
  seconds? : Option Nat := none
  stays : Bool := false
  megabytes : Nat := 200
  namesSame : Bool := false
  root : String := ""

def parseOptions (options : Options) : List String → Option Options
  | "--input" :: folder :: rest => parseOptions { options with input := folder } rest
  | "--output" :: folder :: rest => parseOptions { options with output := folder } rest
  | "--texmf" :: folder :: rest => parseOptions { options with trees := options.trees ++ [folder] } rest
  | "--search" :: folder :: rest => parseOptions { options with search := options.search ++ [folder] } rest
  | "--format" :: file :: rest => parseOptions { options with format? := some file } rest
  | "--initex" :: rest => parseOptions { options with isInitex := true } rest
  | "--utc-offset" :: minutes :: rest => do parseOptions { options with utcOffset := ← minutes.toInt? } rest
  | "--ask" :: rest => parseOptions { options with asks := true } rest
  | "--progress" :: rest => parseOptions { options with tellsProgress := true } rest
  | "--dvi" :: rest => parseOptions { options with writesDvi := true } rest
  | "--synctex" :: rest => parseOptions { options with writesSynctex := true } rest
  | "--sources" :: rest => parseOptions { options with marksSources := true } rest
  | "--before" :: code :: rest => parseOptions { options with opening := code } rest
  | "--seconds" :: number :: rest => do parseOptions { options with seconds? := some (← number.toNat?) } rest
  | "--stay" :: rest => parseOptions { options with stays := true } rest
  | "--states" :: number :: rest => do parseOptions { options with megabytes := ← number.toNat? } rest
  | "--same" :: rest => parseOptions { options with namesSame := true } rest
  | [root] => do
    guard (!root.startsWith "-" && !options.input.isEmpty && !options.output.isEmpty)
    guard (options.isInitex != options.format?.isSome)
    return { options with root }
  | _ => none

/-- Whether the name of a job's format, or of its root file if it has no format, has some letters in it. The folders that the
file is in don't count. -/
def isNamed (options : Options) (letters : String) : Bool :=
  let path := System.FilePath.mk (options.format?.getD options.root)
  ((path.fileName.getD "").splitOn letters).length > 1

def isLatex (options : Options) : Bool := isNamed options "latex"

def isXeTeX (options : Options) : Bool := ["xetex", "xelatex"].any (isNamed options)

/-- The configuration for a job that starts now. -/
def currentConfig (options : Options) : IO Engine.Config := do
  let (moment, utcOffset) ← startTime options.utcOffset
  let now := localTime moment utcOffset
  return {
    initex := options.isInitex
    isXeTeX := isXeTeX options
    jobName? := if options.opening.isEmpty then none else (System.FilePath.mk options.root).fileStem
    second := Int32.ofInt now.second.val
    time := Int32.ofInt (60 * now.hour.val + now.minute.val)
    day := Int32.ofInt now.day.val
    month := Int32.ofInt now.month.val
    year := Int32.ofInt now.year
    utcOffset := Int32.ofInt utcOffset }

/-- Whether TeX Live's package `cm-super` has the outlines of a font. -/
def isInCmSuper (font : String) : Bool :=
  ["ec", "tc", "la", "lb", "lc", "rx"].any (font.startsWith ·) && font.length == 8 && (font.drop 4).all Char.isDigit

/-- A file that TeX Live has in one package with the entry of a font in the font map, if a complaint is about a font without
an entry. -/
def outlines? (complaint : String) : Option String := do
  let font ← complaint.dropPrefix? "the font map has no entry for "
  return if isInCmSuper font.copy then "cm-super-t1.enc" else s!"{font}.pfb"

/-- Tells the author what complaints about the PDF mean, worded like LaTeX's warnings so that editors list it. -/
def warnings (complaints : Array String) : Array String :=
  let font? (complaint : String) : Option String := (complaint.splitOn " ").find? isInCmSuper
  let missing := complaints.filterMap font?
  let others := complaints.filter fun complaint => (font? complaint).isNone
  let others := others.map fun complaint => s!"Some text may look wrong: {complaint}. \
    Its package may be missing in TeX Live, or you can choose another font."
  let missing := if missing.isEmpty then #[] else #[s!"Some text looks wrong, because there are no outlines for \
    {", ".intercalate missing.toList}. They are in TeX Live's package cm-super."]
  (missing ++ others).map ("leantex Warning: " ++ ·)

/-- Says what the author should know about some drawings, and where the first one is. -/
def remarkOn (remark : Pdf.Write.Remark) : String :=
  let { text, advice, drawing, isWarning, others, place? } := remark
  let place := place?.elim "" fun (file, line) => s!"{file}:{line}: "
  let others := match others with
    | #[] => ""
    | #[other] => s!" and {other}"
    | _ => s!" and {others.size} other drawings"
  let kind := if isWarning then "Warning" else "Info"
  s!"leantex {kind}: {place}{text}, in {drawing}{others}.{if advice.isEmpty then "" else s!" {advice}."}"

/-- The programs that a document can run, and those that it can only run through a shell. -/
def programs : List (String × Program) × Shell := (
  [("makeindex", Index.makeindex), ("repstopdf", repstopdf Ps.convert), ("kpsewhich", kpsewhich), ("latexminted", Pygments.latexminted),
    ("inkscape", Svg.inkscape)],
  { isNeededBy := fun name contents =>
      Pygments.runsPygmentize name contents || Engine.runsLatex name || Svg.asksForInkscape name
    programs := [("epstopdf", repstopdf Ps.convert), ("pygmentize", Pygments.pygmentize), ("python3", Pygments.python),
      ("python", Pygments.python)] })

/-- What a process that stays keeps of the last whole PDF, because it takes a while to make that anew for each page. -/
structure Shelf where
  fonts : Std.HashMap String Pdf.FontSource := {}
  /-- What Metafont has made for fonts without outlines, by their names and sizes. -/
  bitmaps : Std.HashMap (String × Scaled) (Option (Except String Font.BitmapFont)) := {}
  /-- What pages can need of the last whole PDF, and the PDF itself. -/
  latest : Pdf.OnePage.Last × Pdf.Whole := ({}, {})
  /-- The same for the PDF that people see. A pass that nobody wants any more can have made another one since. -/
  seen : Pdf.OnePage.Last × Pdf.Whole := ({}, {})
  /-- Pictures that had to be made for the last PDFs, and how many bytes they take. -/
  pictures : Pdf.Embed.MadePictures := {}
  size : Nat := 0

/-- Keeps pictures for the next PDF. They can take a third of the memory that there is for what a process knows. -/
def Shelf.keep (shelf : Shelf) (options : Options) (pictures : Pdf.Embed.MadePictures) : Shelf :=
  let (pictures, size) := pictures.within (options.megabytes * 1048576 / 3)
  { shelf with pictures, size }

/-- Waits for a task. Meanwhile, `attend` can do something else, and says whether anybody still wants the result. -/
def wait {α : Type} (attend : BaseIO Bool) (task : Task α) : IO Unit := do
  while !(← IO.hasFinished task) do
    if !(← attend) then throw <| .userError "the job has ended before that."
    IO.sleep 2

/-- Works something out in a thread of its own. -/
def workOut {α : Type} (attend : BaseIO Bool) (work : Unit → α) : IO α := do
  let task := Task.spawn work .dedicated
  wait attend task
  return task.get

/-- Writes the PDF of a document, and a file that says where everything in it was read. If the process stays, it can `attend` to something
else meanwhile. -/
def writePdf (options : Options) (project : Project) (files : FileAccess) (foundry : Mf.Foundry) (press : Dvips.Press)
    (shelf : IO.Ref Shelf) (attend : BaseIO Bool) : Engine.PdfWriter := fun typeset => do
  let (order, document) ← Dvips.Order.ofDocument files typeset
  let mut prepared ← Pdf.Prepared.find files document
  -- To ask for outlines may bring their font map, too.
  if ← (prepared.complaints.filterMap outlines?).anyM fun file => return (← files.read file).isSome then
    prepared ← Pdf.Prepared.find files document
  let { bitmapResolution, bitmapMode, .. } := document.extras
  if options.stays then shelf.modify fun { seen, pictures, size, .. } => { fonts := prepared.sources, seen, pictures, size }
  let make? (name : String) (metrics : Font.Metrics) (size : Scaled) : IO (Option (Except String Font.BitmapFont)) := do
    if !(← attend) then return none
    let made? ← foundry.bitmaps? bitmapResolution bitmapMode name metrics size
    if options.stays then shelf.modify fun shelf => { shelf with bitmaps := shelf.bitmaps.insert (name, size) made? }
    return made?
  prepared ← prepared.addBitmaps make?
  let (printed, complaints) ← if options.stays then press.print files order prepared (wait attend) else press.print files order prepared
  prepared := printed
  let texts ← document.sources.mapM fun path =>
    return (← (IO.FS.readBinFile s!"{project.input}/{path}").toBaseIO).toOption.getD .empty
  let { pictures, .. } ← shelf.get
  let work := fun _ =>
    let written := prepared.write (known := pictures)
    let sources? := if options.marksSources then some (Pdf.Sources.ofDocument written.document texts).encode else none
    (written, sources?, Pdf.LostLetters.search typeset, if options.stays then Pdf.OnePage.Last.ofDocument document else {})
  let (written, sources?, found, last) ← if options.stays then workOut attend work else pure (work ())
  if options.stays then
    let latest := (last, { written.whole with isNaming := options.namesSame })
    shelf.modify fun shelf => { shelf.keep options written.made with latest }
  if let some sources := sources? then
    files.write s!"{(System.FilePath.mk project.root).fileStem.getD project.root}.sources" sources
  let messages := warnings written.complaints ++ written.remarks.map remarkOn ++ complaints.map (s!"leantex Warning: {·}.")
  return (written.pdf, messages ++ (← Pdf.LostLetters.report files typeset texts found))

/-- Writes a PDF with the last page of a document, and says where everything on it was read. -/
def writePage (options : Options) (project : Project) (files : FileAccess) (foundry : Mf.Foundry) (press : Dvips.Press)
    (shelf : IO.Ref Shelf) (document : Document) : IO (ByteArray × ByteArray) := do
  let { fonts, bitmaps, pictures, seen := (last, whole), .. } ← shelf.get
  let (order, page) ← Dvips.Order.ofDocument files (Pdf.OnePage.ofLast document last) document.pages.pop
  let prepared ← Pdf.Prepared.find files page fonts
  shelf.modify ({ · with fonts := prepared.sources })
  let { bitmapResolution, bitmapMode, .. } := document.extras
  let make? (name : String) (metrics : Font.Metrics) (size : Scaled) := do
    if let some made? := bitmaps[(name, size)]? then return made?
    let made? ← foundry.bitmaps? bitmapResolution bitmapMode name metrics size
    shelf.modify fun shelf => { shelf with bitmaps := shelf.bitmaps.insert (name, size) made? }
    return made?
  let { pdf, document, made, .. } := (← press.printPage files order (← prepared.addBitmaps make?)).write whole pictures
  if made.any fun key _ => !pictures.contains key then shelf.modify fun shelf => shelf.keep options (made.union shelf.pictures)
  let known ← project.knowledge?.elim (pure {}) (·.files.get)
  let texts := document.sources.map fun path => (known[s!"{project.input}/{path}"]?.map (·.now true |>.bytes)).getD .empty
  return (pdf, (Pdf.Sources.ofDocument document texts).encode)

def main (arguments : List String) : IO UInt32 := do
  let some options := parseOptions {} arguments
    | IO.eprintln usage; return 2
  let load := Trees.load options.trees (isLatex options) (isXeTeX options)
  let format? ← options.format?.mapM (IO.FS.readBinFile ·)
  let { input, output, search, opening, root, seconds?, stays, .. } := options
  let knowledge ← Knowledge.new stays
  let project : Project := { input, output, root, search, trees := ← load, knowledge? := some knowledge }
  let config ← currentConfig options
  let { time, day, month, year, .. } := config
  let start ← IO.monoMsNow
  let waited ← IO.mkRef 0
  let ask ← IO.mkRef fun name => do
    let start ← IO.monoMsNow
    let isInstalled ← Project.ask name
    waited.modify (· + ((← IO.monoMsNow) - start))
    return isInstalled
  let attend ← IO.mkRef (return true)
  let foundry ← Mf.Foundry.new (← if options.asks then project.accessAsking load (do (← ask.get) ·) else project.access) { time, day, month, year }
  let files := Svg.hidingOutdated foundry.access
  let (stdout, stderr) := (← IO.getStdout, ← IO.getStderr)
  let isLate ← IO.mkRef false
  let shelf ← IO.mkRef {}
  let press ← Dvips.Press.new
  let (programs, shell) := programs
  let job : Engine.Job := {
    config
    files
    terminal := {
      write := fun bytes => discard (do stdout.write bytes; stdout.flush : IO Unit).toBaseIO
      readLine := return none
      shipped := fun pages => do
        if options.tellsProgress then
          discard (do stderr.putStrLn s!"{Project.progress}{pages}"; stderr.flush : IO Unit).toBaseIO }
    format?
    firstLine? := some (if !opening.isEmpty then s!"{opening}\\input\{{root}}"
      else if root.contains ' ' then s!"\"{root}\"" else root).toUTF8
    interaction? := some Engine.nonstopMode
    writesDvi := options.writesDvi
    writePdf? := some (writePdf options project files foundry press shelf (do (← attend.get)))
    atEnd := Engine.writeCommands
    programs
    shell
    writesSynctex := options.writesSynctex
    marksSources := options.marksSources
    watch? := if stays then some fun _ => do (← attend.get) else seconds?.map fun seconds _ => do
      isLate.set (start + (← waited.get) + 1000 * seconds < (← IO.monoMsNow))
      return !(← isLate.get) }
  -- What it takes to write the PDF of a picture is of no use for the pages of the document.
  let writePicture : Engine.PdfWriter := fun document => do
    writePdf { options with marksSources := false } project files foundry (← Dvips.Press.new) (← IO.mkRef {}) (do (← attend.get)) document
  let latex := { job with writePdf? := some writePicture }.latexPrograms (currentConfig options) knowledge
  let job := { job with shell := { shell with programs := latex ++ shell.programs } }
  if stays then
    Stay.run {
      project, job, configNow := currentConfig options, remember := foundry.remember, ask, attend, seconds?, megabytes := options.megabytes
      writePage := writePage options project files foundry press shelf
      taken := return (← shelf.get).size + (← press.size)
      publish := shelf.modify fun shelf => { shelf with seen := shelf.latest } }
    return 0
  let isClean ← job.run
  project.writeSought files
  return if ← isLate.get then 124 else if isClean then 0 else 1

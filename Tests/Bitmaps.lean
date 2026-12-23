import Pdf.Reader
import Tests.TexLive

/-!
Fonts made with Metafont, in the PDFs of `leantex` and of TeX Live's `pdftex`. The documents turn off the font map, so that all of
their fonts consist of pixels. Both programs have to describe the fonts in the same way, down to the last pixel, and put their
characters in the same places.
-/

open Pdf Tests
open System (FilePath)

/-- Files by name. -/
abbrev Files := List (String × String)

/-- A document for TeX without a format. Each font is on a page of its own, with all characters. -/
def document (fonts : List String) (settings : String := "") : String :=
  let characters := String.join ((List.range 256).map fun code => s!"\\char{code} ")
  let pages := fonts.map fun font => s!"\\font\\f={font} \\shipout\\hbox\{\\f {characters}}\n"
  s!"\\catcode`\\\{=1 \\catcode`\\}=2 \\pdfoutput=1 \\pdfpkresolution=600 \\pdfmapfile\{}{settings}\n{String.join pages}\\end\n"

/-! ## Running the programs -/

/-- Runs a program in a folder. TeX Live keeps the fonts that it makes in there, too, and has to make all of them: it comes with
pictures of a few fonts whose sources have changed since. Returns what the program has left under some names. -/
def runIn (folder : FilePath) (command : String) (arguments : List String) (names : List String) : IO (List (Option ByteArray)) := do
  let place (name : String) := (name, some (folder / name).toString)
  discard <| IO.Process.output {
    cmd := command, args := arguments.toArray, cwd := folder
    env := #[place "VARTEXFONTS", place "TEXMFVAR", ("PKFONTS", some "."), ("SOURCE_DATE_EPOCH", some "0")] }
  names.mapM fun (name : String) => return (← (IO.FS.readBinFile (folder / name)).toBaseIO).toOption

def writeFiles (folder : FilePath) (files : Files) : IO Unit := do
  IO.FS.createDirAll folder
  for (name, content) in files do IO.FS.writeFile (folder / name) content

def runLeantex (folder : FilePath) (names : List String) : IO (List (Option ByteArray)) := do
  let program := (← IO.appPath).withFileName "leantex"
  let some texLive := (← texLive).parent | throw (.userError "TeX Live is not in a folder")
  runIn folder program.toString ["--initex", "--input", ".", "--output", ".", "--texmf", texLive.toString, "*job.tex"] names

/-! ## Comparing what they write -/

/-- An object of a PDF in words, with all that it refers to. Leaves out `/.notdef`, with which pdfTeX marks codes that have no
character. -/
partial def describe (file : File) (object : Object) : String :=
  match file.resolve object with
  | .null => "null"
  | .bool value => toString value
  | .int value => toString value
  | .real value => toString value.toFloat
  | .string bytes => s!"({Syntax.latin1 bytes})"
  | .name name => s!"/{name}"
  | .array items =>
    let isEmpty (index : Nat) : Bool := (items[index]?.bind (·.toName?)) == some ".notdef"
    let items := (items.zipIdx.filter fun (_, index) => !isEmpty index && !isEmpty (index + 1)).map (·.1)
    s!"[{" ".intercalate (items.map (describe file)).toList}]"
  | .dict dict =>
    let entries := (dict.entries.qsort (·.1 < ·.1)).map fun (key, value) => s!"/{key} {describe file value}"
    s!"<<{" ".intercalate entries.toList}>>"
  | .stream dict data => s!"stream {Syntax.latin1 (file.decode dict data).data}"
  | .ref .. => "nothing"

/-- The first place where two texts differ, with what stands around it. -/
def difference (ours theirs : String) : String :=
  let (ours, theirs) := (ours.toList, theirs.toList)
  let same := ((ours.zip theirs).takeWhile fun (a, b) => a == b).length
  let around (text : List Char) := String.ofList ((text.drop (same - 60)).take 120)
  s!"{(around ours).quote} should be {(around theirs).quote}"

/-- Where the outline of each character of a page starts. -/
def places (reader : Reader) (page : Nat) : Array (Float × Float) :=
  let drawing := reader.draw page
  drawing.commands.filterMap fun
    | .glyph glyph place _ => do
      let .move x y ← drawing.glyphs[glyph]!.outline[0]? | none
      return (place.applyX x y, place.applyY x y)
    | _ => none

/-- Whether two places are less than a fiftieth of a point apart. -/
def isNear (a b : Float × Float) : Bool := (a.1 - b.1).abs < 0.02 && (a.2 - b.2).abs < 0.02

/-- Both programs with one document. -/
structure Job where
  name : String
  /-- As TeX wants to have them after `\font\f=`. -/
  fonts : List String
  settings : String := ""
  /-- Sources of fonts that belong to the document. -/
  sources : Files := []

def Job.pdfs (job : Job) : IO (Option ByteArray × Option ByteArray) := IO.FS.withTempDir fun folder => do
  let files := ("job.tex", document job.fonts job.settings) :: job.sources
  writeFiles (folder / "ours") files
  writeFiles (folder / "theirs") files
  let ours ← runLeantex (folder / "ours") ["job.pdf"]
  let theirs ← runIn (folder / "theirs") "pdftex" ["-ini", "-interaction=batchmode", "*job.tex"] ["job.pdf"]
  return (ours.head!, theirs.head!)

def Job.compare (job : Job) (ours theirs : ByteArray) : TestM Unit := do
  let (.ok ours, .ok theirs) := (Reader.ofBytes ours, Reader.ofBytes theirs) | check s!"{job.name} can be read" false
  check s!"{job.name} has all pages" (ours.pages.size == job.fonts.length && theirs.pages.size == job.fonts.length)
    s!"{ours.pages.size} and {theirs.pages.size}"
  for font in job.fonts, page in [0:job.fonts.length] do
    let describe (reader : Reader) : String :=
      let { file, pages, .. } := reader
      _root_.describe file ((file.getDict (pages.getD page default).dict "Resources").get "Font")
    let (our, their) := (describe ours, describe theirs)
    check s!"{font} in {job.name}" (our == their) (if our == their then "" else difference our their)
    let (our, their) := (places ours page, places theirs page)
    check s!"the characters of {font} in {job.name} are in their places"
      (our.size == their.size && (our.zip their).all fun (a, b) => isNear a b) s!"{our.size} and {their.size}"

def checkJobs (jobs : List Job) : TestM Unit := do
  let tasks ← jobs.mapM fun job => IO.asTask (prio := .dedicated) job.pdfs
  for (job, task) in jobs.zip tasks do
    match ← IO.ofExcept task.get with
    | (some ours, some theirs) => job.compare ours theirs
    | (ours, theirs) => check s!"{job.name} becomes a PDF" false s!"ours: {ours.isSome}, TeX Live's: {theirs.isSome}"

/-! ## Fonts -/

/-- Whether TeX Live has the source of a font here. -/
def hasSource (name : String) : IO Bool :=
  return (← IO.Process.output { cmd := "kpsewhich", args := #[s!"{name}.mf"] }).exitCode == 0

/-- Splits a list into parts of a length. -/
partial def parts (size : Nat) (list : List String) : List (List String) :=
  if list.isEmpty then [] else list.take size :: parts size (list.drop size)

/-- Fonts of all kinds. The basic TeX Live has the sources of the first two lines. The last fonts have none for their size, but
one for all sizes. -/
def testFonts : TestM Unit := do
  let own := ["cmr10", "cmmi7", "cmsy5", "cmex10", "cmtt10", "cmcsc10", "msbm10", "lasy10", "line10", "lcircle10", "logo10", "manfnt",
    "ecrm1000", "tcrm1000",
    "bbm10", "bbmbx10", "cmttb10", "cmbcsc10", "wevasl14", "yinit", "dsrom10", "wasy10", "stmary10", "rsfs10", "skak10", "csr10", "tipa10"]
  let general := [("ecrm1234", "ecrm"), ("cmr11", "b-cmr"), ("csu12", "cscode"), ("grmn1234", "cbgreek"), ("larm1000", "lacodes")]
  let known ← (own.map (fun font => (font, font)) ++ general).filterM fun (_, source) => (hasSource source : IO Bool)
  let fonts := known.map (·.1)
  IO.println s!"{fonts.length} fonts of TeX Live"
  checkJobs <| (parts 5 fonts).map fun fonts => { name := s!"a document with {", ".intercalate fonts}", fonts }

/-- Sizes near those that TeX Live has fonts for are taken for them. -/
def testSizes : TestM Unit :=
  checkJobs [
    { name := "a document in many sizes", fonts := ["cmr10 at 1.7pt", "cmr10 at 5pt", "cmr10 at 9.5pt", "cmr10", "cmr10 at 10.0001pt",
        "cmr10 at 10.92pt", "cmr10 at 10.95pt", "cmr10 at 10.97pt", "cmr10 scaled 1200", "cmr10 at 17.28pt", "cmr10 at 40pt"] },
    { name := "a document for a printer with 300 dots per inch", fonts := ["cmr10", "cmr10 at 12pt"], settings := "\\pdfpkresolution=300" },
    { name := "a document for a printer of its own choice", fonts := ["cmr10", "cmr10 at 12pt"]
      settings := "\\pdfpkresolution=300 \\pdfpkmode{cx}" },
    { name := "a document for a printer with 1200 dots per inch", fonts := ["cmr5"], settings := "\\pdfpkresolution=1200" }]

/-! ## Fonts of a document -/

/-- Characters that are blank, below the line, wide, and far away, without width and with a negative one, and with a hole. -/
def oddFont : String := r#"mode_setup; u#:=1pt#; define_pixels(u); font_size 10pt#;
beginchar("a",5u#,5u#,0); fill unitsquare scaled 4u; endchar;
beginchar("b",5u#,5u#,0); endchar;
beginchar("c",5u#,5u#,2u#); fill unitsquare scaled 4u shifted (-2u,-2u); endchar;
beginchar("d",20u#,5u#,0); fill unitsquare xscaled 18u yscaled .2u shifted (u,3u); endchar;
beginchar("e",0,5u#,0); fill unitsquare scaled 2u shifted (-u,5u); endchar;
beginchar("f",-3u#,5u#,0); fill unitsquare scaled 2u; endchar;
beginchar("g",5u#,5u#,0); fill unitsquare scaled 4u; unfill unitsquare scaled 2u shifted (u,u); endchar;
beginchar("h",0,5u#,0); endchar;
beginchar("i",-3u#,5u#,0); endchar;
beginchar("j",100.07u#,5u#,0); endchar;
beginchar("k",5u#,5u#,3u#); fill unitsquare xscaled 9 yscaled 300 shifted (-300,-4); endchar;
beginchar(200,5.123u#,5u#,0); fill (0,0)--(4u,0)--(2u,4u)--cycle; endchar;
fontdimen 2: 3.3pt#, 1pt#, 1pt#, 4pt#, 10pt#;
end
"#

def testOwnFonts : TestM Unit := do
  checkJobs [{ name := "a document with its own font", fonts := ["odd", "odd at 7.3pt", "odd scaled 2345"], sources := [("odd.mf", oddFont)] }]
  IO.FS.withTempDir fun folder => do
    let mistake := oddFont.replace "font_size 10pt#;" "font_size 10pt#; oops;"
    writeFiles folder [("job.tex", document ["odd"]), ("odd.mf", mistake)]
    let [pdf?, log?] ← runLeantex folder ["job.pdf", "job.log"] | return
    check "a font with a mistake is shown" pdf?.isSome
    let log := (log?.map (Syntax.latin1 ·)).getD ""
    check "and the log says so" ((log.replace "\n" "").contains "the source of the font odd has an error: Isolated expression in line 1") log

/-- What Metafont has made is there for the next job, unless it was not written to the end. -/
def testKeeping : TestM Unit := IO.FS.withTempDir fun folder => do
  writeFiles folder [("job.tex", document ["cmr10", "ecrm1234"])]
  let names := ["job.pdf", "fonts/ljfour/cmr10.600.gf", "fonts/ecrm1234.tfm"]
  let first ← runLeantex folder names
  check "the output folder has the fonts" (first.all Option.isSome)
  let made : IO (List IO.FS.SystemTime) := (names.drop 1).mapM fun (name : String) => return (← (folder / name).metadata).modified
  let before ← made
  check "the next job writes the same" ((← runLeantex folder names) == first)
  check "without making them again" ((← made) == before)
  for (name, bytes?) in names.zip first do IO.FS.writeBinFile (folder / name) ((bytes?.getD .empty).extract 0 100)
  check "fonts that are not whole are made again" ((← runLeantex folder names) == first)

def main : IO UInt32 := runTests do
  match ← (run "kpsewhich" #["-engine=metafont", "mf.base"]).toBaseIO with
  | .error _ => IO.println "TeX Live is not installed, or it lacks Metafont, so there is nothing to compare with."
  | .ok _ =>
    testFonts
    testSizes
    testOwnFonts
    testKeeping

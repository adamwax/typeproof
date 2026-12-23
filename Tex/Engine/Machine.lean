import Std.Data.HashMap
import Tex.Dealings
import Tex.Dvipdfmx.State
import Tex.Files
import Tex.Machine.Layout
import Tex.PdfTeX.State
import Tex.Shell
import Tex.XeTeX.Encodings
import Tex.XeTeX.State

/-!
# The machine TeX runs on

All of TeX's integer state (the globals, `mem`, `eqtb`, the hash table, the stacks, the font tables, the string pool)
lives in one `Memory`. A `memory_word` takes two consecutive cells, its right half and its left half; the module
`Tex.Engine.Memory` describes the encoding.
-/

namespace Tex.Engine

/-- TeX's `integer`. `tex.web` tests for overflow before it can happen, so wrapping never shows. -/
abbrev Integer := Int32
/-- An index into `mem` or `eqtb`. -/
abbrev Pointer := Int32
/-- A dimension in units of 2⁻¹⁶pt. `Tex.Scaled` is the same quantity in the shared page model. -/
abbrev Scaled := Int32
/-- The number of a string in the string pool. -/
abbrev StrNumber := Int32

/-- The capacities `tex.web` calls "constants in the outer block" (§11, §12), chosen per run. -/
structure Config where
  /-- Whether this run is `INITEX`. -/
  initex : Bool := false
  /-- Whether `INITEX` is that of XeTeX. The format tells it to all other runs. -/
  isXeTeX : Bool := false
  memTop : Int32 := 5000000
  memMax : Int32 := 5000000
  bufSize : Int32 := 200000
  errorLine : Int32 := 79
  halfErrorLine : Int32 := 50
  maxPrintLine : Int32 := 79
  stackSize : Int32 := 10000
  maxInOpen : Int32 := 100
  fontMax : Int32 := 9000
  fontMemSize : Int32 := 8000000
  paramSize : Int32 := 20000
  nestSize : Int32 := 1000
  /-- The most strings that a job can add to those it starts with; `poolSize` limits their characters. -/
  maxStrings : Int32 := 500000
  poolSize : Int32 := 6250000
  saveSize : Int32 := 200000
  trieSize : Int32 := 1100000
  trieOpSize : Int32 := 35111
  dviBufSize : Int32 := 16384
  hashSize : Int32 := 665536
  /-- A prime number of at most 85% of `hashSize`. Names that hash to the same place go above it. -/
  hashPrime : Int32 := 222823
  hyphSize : Int32 := 8191
  /-- How deep expansions can be nested, as when a macro reads a number that starts with the same macro. -/
  expandDepth : Int32 := 10000
  /-- Whether characters 128–255 print as themselves instead of in `^^` notation (§49). -/
  eightBit : Bool := true
  /-- Whether the transcript is as TeX Live's programs write it where they differ from Knuth's. It names the files that
  `\openout` opens, and errors at the end of the output routine still show the routine. -/
  isTexLive : Bool := true
  /-- What the job is called, whichever file it reads first. -/
  jobName? : Option String := none
  /-- Minutes since midnight, day, month and year, for §241, and the seconds that `\pdfcreationdate` adds. -/
  second : Int32 := 0
  time : Int32 := 12 * 60
  day : Int32 := 4
  month : Int32 := 7
  year : Int32 := 1776
  /-- How many minutes that time is ahead of UTC. -/
  utcOffset : Int32 := 0
  /-- Whether the first error ends the job. -/
  haltsOnError : Bool := false

/-- The user's terminal. -/
structure Terminal where
  write : ByteArray → BaseIO Unit
  /-- The next line without its terminator, or `none` at end of file. -/
  readLine : BaseIO (Option ByteArray)
  /-- Hears how many pages are done, after each of them. -/
  shipped : Nat → BaseIO Unit := fun _ => return

/-- How many elements of an array in ascending order are at most `limit`, going by what `key` says about each. -/
@[specialize] def countUpTo {α : Type} [Inhabited α] (array : Array α) (key : α → Nat) (limit : Nat) : Nat :=
  go 0 array.size
where
  /-- That is known for all elements but those from `low` to `high`. -/
  go (low high : Nat) : Nat :=
    if low < high then
      let middle := (low + high) / 2
      if key array[middle]! <= limit then go (middle + 1) high else go low middle
    else low
  termination_by high - low

/-- Where something was read: the position of its first byte in the text of all files of the project, one after another in
the order in which the job has opened them. It counts from 1, and 0 means that nobody knows.

Few authors know what is in a class or a package, even if it is in their project. So its text has negative places, and what comes from it leads
to where the author has used it, just as if TeX Live had the file. -/
abbrev SourcePlace := Int32

/-- Whether a file has a class or a package, or a style for citations. -/
def isPackage (path : String) : Bool :=
  (System.FilePath.extension path).any ["cls", "clo", "sty", "bbx", "cbx", "lbx"].contains

/-- The position that a place stands for. -/
def SourcePlace.position (place : SourcePlace) : Nat :=
  (if place < 0 then place + Int32.minValue else place).toNatClampNeg

/-- A file of the project that the job has read. -/
structure SourceFile where
  /-- Its path in the project. -/
  path : String
  /-- By what path the process knows it, and which version of it the job has read. -/
  file : String := ""
  version : Nat := 0
  /-- The place of its first byte, and how many places it has. If the process stays, there are some for what is still to come. -/
  first : Nat
  room : Nat
  /-- The positions in it at which its lines start, and the first one after it. -/
  lines : Array Nat
  /-- What has changed since it was read. In that case, `lines` are those after the changes. -/
  edits : Array Edit := #[]
  /-- Where the command was read that has opened it. -/
  opener : SourcePlace := 0
deriving Inhabited

/-- The place of its first byte. -/
def SourceFile.start (source : SourceFile) : SourcePlace :=
  let first := Int32.ofNat source.first
  if isPackage source.path then first + Int32.minValue else first

/-- How many places a file gets that can still become longer. -/
def roomFor (bytes : ByteArray) : Nat := 2 * bytes.size + 0x10000

/-- The first place that no file has. -/
def firstFreePlace (sources : Array SourceFile) : Nat :=
  sources.back?.elim 1 fun { first, room, .. } => first + room

/-- A byte in the project. -/
structure SourceByte where
  /-- The position of its file in `Env.sources`. -/
  file : Nat := 0
  /-- The number of its line, which counts from 1, or 0 if nobody knows. -/
  line : Nat := 0
  column : Nat := 0
  /-- The first place after that line. -/
  lineLimit : SourcePlace := 1

/-- Where a byte is after some changes. Nobody knows that if it is not there any more. -/
private def positionAfter? (edits : Array Edit) (position : Nat) : Option Nat :=
  edits.foldlM (init := position) fun position { start, stop, newStop } =>
    if position < start then some position else if stop ≤ position then some (position - stop + newStop) else none

/-- The byte at a place. -/
def SourcePlace.byte (place : SourcePlace) (sources : Array SourceFile) : SourceByte :=
  if place == 0 then {} else
    let position := place.position
    let file := countUpTo sources (·.first) position - 1
    let { first, lines, edits, .. } := sources[file]!
    match positionAfter? edits (position - first) with
    | none => { lineLimit := place + 1 }
    | some position =>
      let line := countUpTo lines id position
      { file, line, column := position - lines[line - 1]!
        lineLimit := if edits.isEmpty then Int32.ofNat (first + lines[line]!) else place + 1 }

/-- The place of the byte with such a line and column. -/
def SourceFile.placeOf (source : SourceFile) (line column : Nat) : SourcePlace :=
  let { first, lines, edits, .. } := source
  let position := edits.foldr (init := lines[line - 1]! + column) fun { start, stop, newStop } position =>
    if position < start then position else position - newStop + stop
  Int32.ofNat (first + position)

/-- The place of the byte at a position in a text. The bytes after it follow each other in the source too, up to the next
position that has a place of its own. If that place is 0, nobody knows where any of them come from. -/
structure Origin where
  position : Nat
  place : SourcePlace
deriving Inhabited

/-- Where the bytes of a text were read, in the order of their positions. -/
abbrev Origins := Array Origin

/-- The place of the byte at `position`, which comes after the first `count` of the origins and before the others. -/
@[inline] def Origins.placeAfter (origins : Origins) (count position : Nat) : SourcePlace :=
  if count == 0 then 0 else
    let last := origins[count - 1]!
    if last.place == 0 then 0 else last.place + Int32.ofNat (position - last.position)

/-- The place of the byte at `position`. -/
def Origins.placeAt (origins : Origins) (position : Nat) : SourcePlace :=
  origins.placeAfter (countUpTo origins (·.position) position) position

/-- Adds the place of the bytes from a position on, which comes after all others. -/
def Origins.note (origins : Origins) (position : Nat) (place : SourcePlace) : Origins :=
  if origins.placeAfter origins.size position == place then origins else origins.push { position, place }

/-- A text file being read. -/
structure TextFile where
  bytes : ByteArray := .empty
  /-- What its bytes mean in XeTeX. -/
  encoding : XeTex.Encoding := .utf8
  /-- The positions of the last line read and of the next one. -/
  start : Nat := 0
  next : Nat := 0
  /-- The place of its first byte, 0 if it is not in the project, or `ownSource` if the job has written it. Then `origins`
  says where its text comes from. -/
  source : SourcePlace := 0
  origins : Origins := {}
  /-- The number of its reading in `Dealings`, or 0 if it has none. -/
  reading : Nat := 0
deriving Inhabited

/-- A text file being written, with the name that it will have. -/
structure WrittenFile where
  name : String := ""
  bytes : ByteArray := .empty
  origins : Origins := {}
deriving Inhabited

/-- A letter that a font does not have, so that it is missing on the page. Both have the numbers that TeX gives them. -/
structure LostLetter where
  font : Int32
  char : Int32
  place : SourcePlace
  isMath : Bool
deriving BEq, Hashable

/-- Turns a document into a PDF file, and returns it with complaints about what is missing in it. TeX breaks long lines of these, but not
if there is more than one. -/
abbrev PdfWriter := Document → IO (ByteArray × Array String)

/-- A line that a page shows something from. -/
structure PageLine where
  /-- By what path the process knows its file, and the number of the version that it is in. -/
  file : String
  version : Nat
  /-- The position of its first byte. -/
  start : Nat
deriving BEq

/-- A file of the project that a job is reading: its path, the number of its version, and where the next line starts. -/
structure OpenFile where
  path : String
  version : Nat
  next : Nat
deriving BEq, Inhabited

/-- An error that people hear of. -/
structure ErrorNote where
  /-- A number for what it says. -/
  look : UInt64
  /-- The innermost file of the project that the job was reading. An error in the output routine has none. -/
  file? : Option OpenFile
deriving BEq

/-- What a job has left to do when a page is done. -/
structure Rest where
  /-- A number for all that it has read and that is still to come. -/
  look : UInt64 := 0
  /-- The files of the project that are open, and how many it has read, with these. -/
  files : Array OpenFile := #[]
  readings : Nat := 0
deriving Inhabited

/-- What a process that stays wants to know about a page later. -/
structure PageNote where
  /-- A number for all that it shows. -/
  look : UInt64
  /-- The lines that it shows something from, in the order in which it does. A line can come up several times. -/
  lines : Array PageLine
  /-- What was left to do when the page before it was done, and what is left now. -/
  before : Rest
  after : Rest
  /-- How long the job had worked by then, in nanoseconds. Only the process that stays knows that. -/
  time : Nat := 0
  /-- Whether macros have changed something on it since it was made. Only the process that stays knows that, too. -/
  isOutdated : Bool := false
deriving Inhabited

/-- Everything outside the integer state that changes: files, text waiting to be written, and the finished pages. Each part is in
an `f`, which is an `IO.Ref` while the job runs. -/
structure Outside (f : Type → Type) where
  /-- Whether the document has opened a package that needs the shell. -/
  hasShell : f Bool
  termOut : f ByteArray
  logFile : f ByteArray
  dviFile : f ByteArray
  synctexFile : f ByteArray
  /-- The files of the project that the job has read. -/
  sources : f (Array SourceFile)
  /-- Where things on the pages were read in classes and packages, by the places that they have there. -/
  packagePlaces : f (Std.HashMap SourcePlace (Std.HashSet SourcePlace))
  /-- Where the lines come from that the job has written with `\write`. -/
  originsFile : f ByteArray
  /-- `input_file`, indexed by `index`. -/
  inputFile : f (Array TextFile)
  /-- `read_file`, indexed by stream number. -/
  readFile : f (Array TextFile)
  /-- `write_file`, indexed by stream number. -/
  writeFile : f (Array WrittenFile)
  /-- Where the text of each file comes from that the job has written, by the file's name. -/
  origins : f (Std.HashMap String Origins)
  /-- Where the characters in the string pool come from that will be tokens again. -/
  stringOrigins : f Origins
  /-- `help_line`, in the order the lines are printed. -/
  helpLine : f (Array String)
  lostLetters : f (Std.HashSet LostLetter)
  /-- Where characters were read that the OpenType fonts of their words do not have, by the character, the place of the word, and how many bytes come
  before it there. A page can only say where the word starts, so this has those that do not follow from that. -/
  letterPlaces : f (Std.HashMap (UInt32 × SourcePlace × Nat) SourcePlace)
  pages : f (Array Page)
  /-- There is one for each page, and one for each error, if the process stays. -/
  pageNotes : f (Array PageNote)
  errorNotes : f (Array ErrorNote)
  /-- The marks of the page being shipped out. -/
  marks : f (Array Mark)
  pdf : f PdfTex.State
  xeTeX : f XeTex.State
  specials : f Dvipdfmx.State

/-- Does something with each part. -/
@[specialize] def Outside.traverse {f g : Type → Type} (outside : Outside f) (action : {α : Type} → f α → BaseIO (g α)) :
    BaseIO (Outside g) := return {
  hasShell := ← action outside.hasShell
  termOut := ← action outside.termOut
  logFile := ← action outside.logFile
  dviFile := ← action outside.dviFile
  synctexFile := ← action outside.synctexFile
  sources := ← action outside.sources
  packagePlaces := ← action outside.packagePlaces
  originsFile := ← action outside.originsFile
  inputFile := ← action outside.inputFile
  readFile := ← action outside.readFile
  writeFile := ← action outside.writeFile
  origins := ← action outside.origins
  stringOrigins := ← action outside.stringOrigins
  helpLine := ← action outside.helpLine
  lostLetters := ← action outside.lostLetters
  letterPlaces := ← action outside.letterPlaces
  pages := ← action outside.pages
  pageNotes := ← action outside.pageNotes
  errorNotes := ← action outside.errorNotes
  marks := ← action outside.marks
  pdf := ← action outside.pdf
  xeTeX := ← action outside.xeTeX
  specials := ← action outside.specials }

/-- What the job does not change itself, and everything outside the integer state. -/
structure Env extends Outside IO.Ref where
  config : Config
  files : FileAccess
  terminal : Terminal
  writePdf? : Option PdfWriter
  /-- The programs that documents can run, by their names. -/
  programs : List (String × Program)
  shell : Shell
  /-- What the process knows about files if it stays after the job. -/
  knowledge? : Option Knowledge := none
  /-- What to do every now and then while the job runs. It says whether the job goes on. It hears whether the job is between two
  commands, because then there is nothing of the job outside of its memory and of these fields. -/
  watch? : Option (IO.Ref (Bool → BaseIO Bool)) := none

/-- A piece of TeX's program. -/
abbrev TexM := MachineM Env
/-- A procedure of TeX's program whose value, if it has one, fits into 32 bits. -/
abbrev Proc := Tex.Proc Env
/-- A piece of the body of a procedure of TeX's program. -/
abbrev Body := Tex.Body Env
abbrev Global := Tex.Global Env
abbrev Flag := Tex.Flag Env
abbrev Table := Tex.Table Env

@[always_inline, inline] def env : TexM Env := fun _ e => return .done e
@[always_inline, inline] def config {α : Type} (f : Config → α) : TexM α := fun _ e => return .done (f e.config)
/-- §81 -/
@[always_inline, inline] def jumpOut {α : Type} : TexM α := .jumpOut
@[always_inline, inline] def readCell (i : UInt32) : TexM Int32 := .readCell i
@[always_inline, inline] def writeCell (i : UInt32) (v : Int32) : TexM Unit := .writeCell i v

end Tex.Engine

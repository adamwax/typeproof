import Tex.Files
import Tex.Machine.Layout

/-!
# The machine Metafont runs on

This is Knuth's Metafont, ported from `mf.web` like our TeX from `tex.web`, and it runs on the same machine. Section numbers
in this folder are those of `mf.web`. A `memory_word` takes two consecutive cells, its right half and its left half; the
module `Mf.Memory` describes the encoding.
-/

namespace Mf

open Tex

/-- §158. An index into `mem` or `eqtb`. -/
abbrev Pointer := Int32
/-- §101. A number in units of 2⁻¹⁶. -/
abbrev Scaled := Int32
/-- §105. A number in units of 2⁻²⁸. -/
abbrev Fraction := Int32
/-- §106. An angle in units of 2⁻²⁰ degrees. -/
abbrev Angle := Int32
/-- §37. The number of a string in the string pool. -/
abbrev StrNumber := Int32

/-- The capacities that `mf.web` calls "constants in the outer block" (§11, §12), chosen per run. -/
structure Config where
  /-- Whether this run is `INIMF`. -/
  isInimf : Bool := false
  memTop : Int32 := 5000000
  memMax : Int32 := 5000000
  maxInternal : Int32 := 300
  bufSize : Int32 := 200000
  errorLine : Int32 := 79
  halfErrorLine : Int32 := 50
  maxPrintLine : Int32 := 79
  screenWidth : Int32 := 1664
  screenDepth : Int32 := 1200
  stackSize : Int32 := 300
  /-- The most strings that a job can add to those it starts with; `poolSize` limits their characters. -/
  maxStrings : Int32 := 500000
  poolSize : Int32 := 6250000
  moveSize : Int32 := 20000
  maxWiggle : Int32 := 1000
  pathSize : Int32 := 1000
  bistackSize : Int32 := 1500
  ligTableSize : Int32 := 15000
  maxKerns : Int32 := 2500
  maxFontDimen : Int32 := 60
  hashSize : Int32 := 9500
  /-- A prime number of about 85% of `hashSize`. -/
  hashPrime : Int32 := 7919
  maxInOpen : Int32 := 15
  paramSize : Int32 := 150
  /-- Whether characters 128–255 print as themselves instead of in `^^` notation (§49). -/
  eightBit : Bool := true
  /-- Whether the transcript tells what an online display would show (§568). -/
  hasScreen : Bool := false
  /-- Minutes since midnight, day, month and year, for §194. -/
  time : Int32 := 12 * 60
  day : Int32 := 4
  month : Int32 := 7
  year : Int32 := 1776

/-- The user's terminal. -/
structure Terminal where
  write : ByteArray → BaseIO Unit
  /-- The next line without its terminator, or `none` at end of file. -/
  readLine : BaseIO (Option ByteArray)

/-- A text file being read, and the position of its next unread line. -/
structure TextFile where
  bytes : ByteArray := .empty
  next : Nat := 0
deriving Inhabited

/-- Everything outside the integer state: files, and text waiting to be written. -/
structure Env where
  config : Config
  files : FileAccess
  terminal : Terminal
  termOut : IO.Ref ByteArray
  logFile : IO.Ref ByteArray
  gfFile : IO.Ref ByteArray
  tfmFile : IO.Ref ByteArray
  /-- `input_file`, indexed by `index`. -/
  inputFile : IO.Ref (Array TextFile)
  /-- `help_line`, in the order the lines are printed. -/
  helpLine : IO.Ref (Array String)

/-- A piece of Metafont's program. -/
abbrev MfM := MachineM Env
/-- A procedure of Metafont's program whose value, if it has one, fits into 32 bits. -/
abbrev Proc := Tex.Proc Env
abbrev Global := Tex.Global Env
abbrev Flag := Tex.Flag Env
abbrev Table := Tex.Table Env

@[always_inline, inline] def env : MfM Env := fun _ e => return .done e
@[always_inline, inline] def config {α : Type} (f : Config → α) : MfM α := fun _ e => return .done (f e.config)
/-- §76 -/
@[always_inline, inline] def jumpOut {α : Type} : MfM α := .jumpOut
@[always_inline, inline] def readCell (i : UInt32) : MfM Int32 := .readCell i
@[always_inline, inline] def writeCell (i : UInt32) (v : Int32) : MfM Unit := .writeCell i v

end Mf

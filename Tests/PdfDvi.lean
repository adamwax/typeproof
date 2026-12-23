import Pdf.Bytes
import Std.Data.HashMap
import Tex.Page

/-! Reads the DVI files of TeX Live's `tex` into the documents that our engine hands to the PDF writer, so that
the writer can be tested on real pages without it. -/

namespace Tests

open Pdf (word16 word32)
open Pdf.Syntax (byteAt)

/-- The advance widths in a TFM file, as fractions of the font's size in units of 2⁻²⁰. -/
def readTfmWidths (tfm : ByteArray) : Array Nat :=
  let headerWords := word16 tfm 2
  let first := word16 tfm 4
  let last := word16 tfm 6
  let characters := 24 + 4 * headerWords
  let widths := characters + 4 * (last + 1 - first)
  (Array.range 256).map fun code =>
    if first ≤ code && code ≤ last then word32 tfm (widths + 4 * (byteAt tfm (characters + 4 * (code - first))).toNat) else 0

structure DviFont where
  /-- The font's place in the document. -/
  index : Nat
  widths : Array Nat
deriving Inhabited

/-- The registers that `push` saves. -/
structure DviPlace where
  h : Int := 0
  v : Int := 0
  w : Int := 0
  x : Int := 0
  y : Int := 0
  z : Int := 0

structure DviState where
  position : Nat := 0
  place : DviPlace := {}
  saved : List DviPlace := []
  font : DviFont := default
  fonts : Std.HashMap Nat DviFont := {}
  uses : Array Tex.FontUse := #[]
  marks : Array Tex.Mark := #[]
  pages : Array Tex.Page := #[]

abbrev DviM := StateT DviState IO

def natural (data : ByteArray) (size : Nat) : DviM Nat := modifyGet fun state =>
  (size.fold (init := 0) fun index _ value => value * 256 + (byteAt data (state.position + index)).toNat,
    { state with position := state.position + size })

def signed (data : ByteArray) (size : Nat) : DviM Int := do
  let value ← natural data size
  return if value < 256 ^ size / 2 then value else (value : Int) - (256 ^ size : Nat)

def movePlace (f : DviPlace → DviPlace) : DviM Unit := modify fun state => { state with place := f state.place }

def inch : Int := 4736286

def setCharacter (code : Nat) (moves : Bool) : DviM Unit := modify fun state =>
  let { place, font, uses, .. } := state
  let size := (uses.getD font.index default).size
  let width := size * (font.widths.getD code 0 : Nat) / 1048576
  { state with
    marks := state.marks.push (.glyph font.index code.toUInt8 (place.h + inch) (place.v + inch))
    place := if moves then { place with h := place.h + width } else place }

def setRule (data : ByteArray) (moves : Bool) : DviM Unit := do
  let height ← signed data 4
  let width ← signed data 4
  modify fun state =>
    let { place, .. } := state
    { state with
      marks := if height > 0 && width > 0 then state.marks.push (.rule (place.h + inch) (place.v + inch) width height)
        else state.marks
      place := if moves then { place with h := place.h + width } else place }

def defineFont (data : ByteArray) (number : Nat) (findTfm : String → IO ByteArray) : DviM Unit := do
  discard (natural data 4)
  let size ← natural data 4
  discard (natural data 4)
  let area ← natural data 1
  let length ← natural data 1
  let start := (← get).position + area
  let name := Pdf.Syntax.latin1 (data.extract start (start + length))
  let widths := readTfmWidths (← findTfm name)
  modify fun state =>
    let state := { state with position := start + length }
    if state.fonts.contains number then state
    else { state with
      fonts := state.fonts.insert number { index := state.uses.size, widths }
      uses := state.uses.push { name, size } }

def useFont (number : Nat) : DviM Unit := modify fun state => { state with font := state.fonts.getD number default }

/-- Runs commands up to the postamble. -/
partial def runDvi (data : ByteArray) (findTfm : String → IO ByteArray) (width height : Tex.Scaled) : DviM Unit := do
  let command ← natural data 1
  let next := runDvi data findTfm width height
  let { place, .. } ← get
  if command < 128 then setCharacter command true
  else if command < 132 then setCharacter (← natural data (command - 127)) true
  else if command == 132 then setRule data true
  else if command < 137 then setCharacter (← natural data (command - 132)) false
  else if command == 137 then setRule data false
  else if command == 139 then
    discard (natural data 44)
    modify fun state => { state with place := {}, saved := [], marks := #[] }
  else if command == 140 then
    modify fun state => { state with marks := #[], pages := state.pages.push { width, height, marks := state.marks } }
  else if command == 141 then modify fun state => { state with saved := state.place :: state.saved }
  else if command == 142 then
    modify fun state => { state with place := state.saved.headD {}, saved := state.saved.tail }
  else if 143 ≤ command && command < 147 then
    let distance ← signed data (command - 142)
    movePlace fun place => { place with h := place.h + distance }
  else if 147 ≤ command && command < 152 then
    let w ← if command == 147 then pure place.w else signed data (command - 147)
    movePlace fun place => { place with h := place.h + w, w }
  else if 152 ≤ command && command < 157 then
    let x ← if command == 152 then pure place.x else signed data (command - 152)
    movePlace fun place => { place with h := place.h + x, x }
  else if 157 ≤ command && command < 161 then
    let distance ← signed data (command - 156)
    movePlace fun place => { place with v := place.v + distance }
  else if 161 ≤ command && command < 166 then
    let y ← if command == 161 then pure place.y else signed data (command - 161)
    movePlace fun place => { place with v := place.v + y, y }
  else if 166 ≤ command && command < 171 then
    let z ← if command == 166 then pure place.z else signed data (command - 166)
    movePlace fun place => { place with v := place.v + z, z }
  else if 171 ≤ command && command < 235 then useFont (command - 171)
  else if 235 ≤ command && command < 239 then useFont (← natural data (command - 234))
  else if 239 ≤ command && command < 243 then
    let length ← natural data (command - 238)
    modify fun state =>
      let content := data.extract state.position (state.position + length)
      { state with
        position := state.position + length
        marks := state.marks.push (.special (state.place.h + inch) (state.place.v + inch) content) }
  else if 243 ≤ command && command < 247 then defineFont data (← natural data (command - 242)) findTfm
  else if command == 247 then
    discard (natural data 13)
    let length ← natural data 1
    modify fun state => { state with position := state.position + length }
  if command != 248 then next

/-- Reads a DVI file, whose pages are all given the same size. -/
def readDvi (data : ByteArray) (findTfm : String → IO ByteArray) (width height : Tex.Scaled) : IO Tex.Document := do
  let ((), state) ← (runDvi data findTfm width height).run {}
  return { fonts := state.uses, pages := state.pages }

end Tests

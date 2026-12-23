import Font.Tfm.Metrics
import Std.Data.HashMap
import Tex.Files
import Tex.Page
import Tex.WordGap

/-! Virtual fonts, whose characters are put together from characters of other fonts, rules, and specials. -/

namespace Font

/-- A font that a virtual font takes characters from. -/
structure BaseFont where
  number : Nat
  name : String
  /-- Its size as a multiple of the virtual font's own, counted in units of 2⁻²⁰. -/
  scale : Int
  /-- What its metrics should say. The design size is in units of 2⁻²⁰ points. -/
  checksum : Int
  designSize : Int
deriving Repr, Inhabited

structure VirtualFont where
  /-- What the font's metrics should say. -/
  checksum : Int
  designSize : Int
  /-- Characters come from the first of these until a command selects another. -/
  fonts : Array BaseFont := #[]
  /-- For each character, commands of a DVI file that set it. -/
  packets : Std.HashMap Nat ByteArray := {}
  /-- How wide each character should be as a multiple of the font's size, in units of 2⁻²⁰ and in the order of the file. -/
  widths : Array (Nat × Int) := #[]
deriving Inhabited

private def natural (data : ByteArray) (position count : Nat) : Nat :=
  count.fold (init := 0) fun i _ value => 256 * value + (Pdf.Syntax.byteAt data (position + i)).toNat

private def integer (data : ByteArray) (position count : Nat) : Int :=
  let value := natural data position count
  if 2 * value < 256 ^ count then value else (value : Int) - 256 ^ count

def VirtualFont.parse (file : ByteArray) : Except String VirtualFont := do
  if natural file 0 2 != 0xf7ca then throw "the file has no virtual font in it"
  let start := 3 + natural file 2 1
  let mut font : VirtualFont := { checksum := integer file start 4, designSize := integer file (start + 4) 4 }
  let mut position := start + 8
  repeat
    let command := natural file position 1
    if file.size ≤ position then throw "the virtual font has no end"
    if command == 248 then break
    if 248 < command then throw s!"the virtual font has the command {command}"
    if 242 < command then
      let numberEnd := position + command - 241
      let area := natural file (numberEnd + 12) 1
      let start := numberEnd + 14 + area
      let stop := start + natural file (numberEnd + 13) 1
      font := { font with fonts := font.fonts.push {
        number := natural file (position + 1) (command - 242)
        name := Pdf.Syntax.latin1 (file.extract start stop)
        checksum := integer file numberEnd 4
        scale := integer file (numberEnd + 4) 4
        designSize := integer file (numberEnd + 8) 4 } }
      position := stop
    else
      let (length, code, width, start) :=
        if command == 242 then
          (natural file (position + 1) 4, natural file (position + 5) 4, integer file (position + 9) 4, position + 13)
        else (command, natural file (position + 1) 1, (natural file (position + 2) 3 : Int), position + 5)
      font := { font with
        packets := font.packets.insert code (file.extract start (start + length))
        widths := font.widths.push (code, width) }
      position := start + length
  return font

namespace Expand

/-- What the commands of a DVI file do that a packet may have. -/
private inductive Command where
  | set | setRule | put | putRule | push | pop | right | w | x | down | y | z | font | special | none

/-- Says what a command does and how many bytes of numbers follow it. -/
private def Command.decode (command : Nat) : Command × Nat :=
  if command < 128 then (.set, 0)
  else if command < 132 then (.set, command - 127)
  else if command < 133 then (.setRule, 8)
  else if command < 137 then (.put, command - 132)
  else if command < 138 then (.putRule, 8)
  else if command < 141 then (.none, 0)
  else if command < 142 then (.push, 0)
  else if command < 143 then (.pop, 0)
  else if command < 147 then (.right, command - 142)
  else if command < 152 then (.w, command - 147)
  else if command < 157 then (.x, command - 152)
  else if command < 161 then (.down, command - 156)
  else if command < 166 then (.y, command - 161)
  else if command < 171 then (.z, command - 166)
  else if command < 235 then (.font, 0)
  else if command < 239 then (.font, command - 234)
  else if command < 243 then (.special, command - 238)
  else (.none, 0)

/-- What `push` saves and `pop` brings back. -/
private structure Place where
  h : Tex.Scaled := 0
  v : Tex.Scaled := 0
  w : Tex.Scaled := 0
  x : Tex.Scaled := 0
  y : Tex.Scaled := 0
  z : Tex.Scaled := 0

/-- What a character consists of, with its reference point at `(0, 0)`. There is `none` for characters of
fonts that are not virtual. -/
private abbrev Parts := Option (Array Tex.Mark)

private structure State where
  fonts : Array Tex.FontUse
  virtual : Std.HashMap String (Option VirtualFont) := {}
  metrics : Std.HashMap String (Option Metrics) := {}
  /-- What is known already, by the place of the font in `fonts` and the character code. -/
  parts : Std.HashMap (Nat × Nat) Parts := {}

private abbrev M := ReaderT Tex.FileAccess (StateT State IO)

private def readFile {α : Type} (name : String) (parse : ByteArray → Except String α) : M (Option α) := do
  return (← (← read).read name).bind fun file => (parse file).toOption

private def virtualFont? (name : String) : M (Option VirtualFont) := do
  if let some known := (← get).virtual[name]? then return known
  let found ← readFile s!"{name}.vf" VirtualFont.parse
  modify fun s => { s with virtual := s.virtual.insert name found }
  return found

private def metrics? (name : String) : M (Option Metrics) := do
  if let some known := (← get).metrics[name]? then return known
  let found ← readFile s!"{name}.tfm" Metrics.parse
  modify fun s => { s with metrics := s.metrics.insert name found }
  return found

/-- The place of a font in `fonts`. What macros want of it goes for all its widths. -/
private def indexOf (font : Tex.FontUse) : M Nat := do
  let { fonts, .. } ← get
  let isSame (other : Tex.FontUse) := other.name == font.name && other.size == font.size
  if let some index := fonts.findIdx? fun other => isSame other && other.expansion == font.expansion then return index
  let extras := (fonts.find? isSame).elim {} (·.extras)
  modify fun s => { s with fonts := s.fonts.push { font with extras } }
  return fonts.size

private def shift (right down : Tex.Scaled) : Tex.Mark → Tex.Mark
  | .glyph font code x y => .glyph font code (x + right) (y + down)
  | .rule x y width height => .rule (x + right) (y + down) width height
  | .special x y content => .special (x + right) (y + down) content
  | mark => mark

private def addCharacter (parts : Parts) (font code : Nat) (x y : Tex.Scaled) (marks : Array Tex.Mark) :
    Array Tex.Mark :=
  match parts with
  | none => marks.push (.glyph font code.toUInt8 x y)
  | some parts => parts.foldl (init := marks) fun marks part => marks.push (shift x y part)

/-- Runs the commands that set a character of a virtual font. `findParts` says what the characters consist
of that they set in turn. -/
private def runPacket (font : Tex.FontUse) (virtual : VirtualFont) (packet : ByteArray)
    (findParts : (font code : Nat) → M Parts) : M (Array Tex.Mark) := do
  let vertical (value : Int) (size := font.size) : Tex.Scaled := value * size / 2 ^ 20
  let horizontal (value : Int) (size := font.size) : Tex.Scaled :=
    vertical value size * (1000 + font.expansion) / 1000
  let select (base : Option BaseFont) : M Nat :=
    match base with
    | none => indexOf font
    | some { name, scale, .. } => do
      let size := vertical scale
      let shortGap? := (← metrics? name).bind fun { parameters, .. } =>
        Tex.shortGap? (vertical (parameters.getD 1 0) size)
      indexOf { name, size, expansion := font.expansion, shortGap? }
  let mut current ← select virtual.fonts[0]?
  let mut place : Place := {}
  let mut saved : List Place := []
  let mut marks := #[]
  let mut position := 0
  while position < packet.size do
    let opcode := natural packet position 1
    let (command, length) := Command.decode opcode
    let start := position + 1
    let number := natural packet start length
    let distance := integer packet start length
    position := start + length
    match command with
    | .set | .put =>
      let code := if length == 0 then opcode else number
      marks := addCharacter (← findParts current code) current code place.h place.v marks
      if command matches .set then
        let { name, size, .. } := (← get).fonts[current]!
        let width := ((← metrics? name).bind (·.characters.getD code none)).elim 0 (·.width)
        place := { place with h := place.h + horizontal width size }
    | .setRule | .putRule =>
      let height := vertical (integer packet start 4)
      let width := horizontal (integer packet (start + 4) 4)
      if 0 < height && 0 < width then marks := marks.push (.rule place.h place.v width height)
      if command matches .setRule then place := { place with h := place.h + width }
    | .push => saved := place :: saved
    | .pop =>
      place := saved.headD place
      saved := saved.tail
    | .right => place := { place with h := place.h + horizontal distance }
    | .w =>
      let w := if length == 0 then place.w else horizontal distance
      place := { place with h := place.h + w, w }
    | .x =>
      let x := if length == 0 then place.x else horizontal distance
      place := { place with h := place.h + x, x }
    | .down => place := { place with v := place.v + vertical distance }
    | .y =>
      let y := if length == 0 then place.y else vertical distance
      place := { place with v := place.v + y, y }
    | .z =>
      let z := if length == 0 then place.z else vertical distance
      place := { place with v := place.v + z, z }
    | .font =>
      let chosen := if length == 0 then opcode - 171 else number
      current ← select (virtual.fonts.find? (·.number == chosen))
    | .special =>
      marks := marks.push (.special place.h place.v (packet.extract position (position + number)))
      position := position + number
    | .none => pure ()
  return marks

/-- Virtual fonts may take characters from other virtual fonts, until they are `depth` deep. -/
private def findParts : (depth font code : Nat) → M Parts
  | 0, _, _ => return none
  | depth + 1, font, code => do
    if let some known := (← get).parts[(font, code)]? then return known
    let use := (← get).fonts[font]!
    let parts ← (← virtualFont? use.name).mapM fun virtual =>
      runPacket use virtual (virtual.packets.getD code .empty) (findParts depth)
    modify fun s => { s with parts := s.parts.insert (font, code) parts }
    return parts

private def expandPage (page : Tex.Page) : M Tex.Page := do
  let mut marks := .emptyWithCapacity page.marks.size
  for mark in Tex.spreadSources page.marks do
    if let .glyph font code x y := mark then
      marks := addCharacter (← findParts 8 font code.toNat) font code.toNat x y marks
    else marks := marks.push mark
  return { page with marks := Tex.gatherSources marks }

end Expand

/-- Replaces the characters of virtual fonts by what they consist of. -/
def expandVirtualFonts (files : Tex.FileAccess) (document : Tex.Document) : IO Tex.Document := do
  let expand : Expand.M Tex.Document := do
    let pages ← document.pages.mapM Expand.expandPage
    let forms ← document.extras.forms.mapM fun form =>
      return { form with page := ← Expand.expandPage form.page }
    return { document with pages, extras := { document.extras with forms } }
  let (expanded, state) ← (expand.run files).run { fonts := document.fonts }
  return { expanded with fonts := state.fonts }

end Font

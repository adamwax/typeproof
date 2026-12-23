import Std.Data.HashMap
import Tex.Page

/-!
# Where what a PDF shows was read

`leantex --sources` writes this to a file beside the PDF, and the browser client uses it to lead from a page to the source
and back. A page shows glyphs and pictures, which are counted from 0 in the order in which it shows them.

The file has a list of source files and a list of pages. Lists start with the number of their entries, and each entry with
the number of its bytes. Numbers are written seven bits at a time, lowest first. A source file has the number of its revision,
the number of places in it that show a list of references, these places, each as the number of characters before it, and its
name. A page consists of stretches. Each starts with four times the number of glyphs and pictures in it, plus a number for what
they have in common:

* 0: Each was read one character after the one before. The place of the first one follows, as a number of characters after
  the place that would be next. The numbers 0, 1, 2, 3 and 4 stand for 0, -1, 1, -2 and 2 characters.
* 1: The same, with another place: the index of the file, and how many of its characters come before.
* 2: All of them were read at the same place as the last one before them. Commands make such text.
* 3: TeX has added them, as hyphens at the ends of lines.
-/

namespace Pdf

/-- A place in the source: a file, by its index among `Sources.files`, and how many of its characters come before. -/
structure SourcePlace where
  file : Nat
  position : Nat
deriving BEq, Repr, Inhabited

/-- Glyphs and pictures that a page shows one after the other. -/
structure SourceStretch where
  /-- How many the page shows before these. -/
  first : Nat
  count : Nat
  /-- Where the first of them was read. TeX has added those that have no place. -/
  place? : Option SourcePlace
  /-- Whether each was read one character after the one before. Otherwise all were read at one place. -/
  isMoving : Bool := true
deriving BEq, Repr, Inhabited

namespace SourceStretch

/-- Where one of them was read. -/
def placeOf? (stretch : SourceStretch) (number : Nat) : Option SourcePlace :=
  stretch.place?.map fun place =>
    if stretch.isMoving then { place with position := place.position + (number - stretch.first) } else place

end SourceStretch

structure SourceFile where
  /-- `leantex` gives the path of the file in the project here, and the server puts its id in place of that. -/
  name : String
  /-- The revision whose text was compiled, which only the server knows. -/
  revision : Nat := 0
  /-- Where it has commands that show a list of references: how many characters come before each. Everything in such a list was
  read there, because BibTeX and Biber do not tell which entry of a database they have it from. -/
  lists : Array Nat := #[]
deriving BEq, Repr, Inhabited

/-- One page of a `Sources` file. -/
structure SourcePage where
  bytes : ByteArray
deriving Inhabited

structure Sources where
  files : Array SourceFile := #[]
  pages : Array SourcePage := #[]
deriving Inhabited

namespace Sources

/-! ## Numbers -/

def pushNumber (value : Nat) (out : ByteArray) : ByteArray :=
  if value < 128 then out.push value.toUInt8 else pushNumber (value / 128) (out.push (value % 128 + 128).toUInt8)

/-- No number in these files is longer. -/
def longestNumber : Nat := 8

/-- The number at a position. -/
def numberAt (bytes : ByteArray) (position : Nat) : Nat := go longestNumber position
where
  go : (digits position : Nat) → Nat
    | 0, _ => 0
    | digits + 1, position =>
      if h : position < bytes.size then
        let digit := bytes[position].toNat
        if digit < 128 then digit else digit - 128 + 128 * go digits (position + 1)
      else 0

/-- Where the number at a position ends. -/
def endOfNumber (bytes : ByteArray) (position : Nat) : Nat := go longestNumber position
where
  go : (digits position : Nat) → Nat
    | 0, position => position
    | digits + 1, position =>
      if h : position < bytes.size then if bytes[position] < 128 then position + 1 else go digits (position + 1)
      else bytes.size

/-! ## Writing -/

/-- Takes in one more glyph or picture. -/
def add (stretches : Array SourceStretch) (place? : Option SourcePlace) : Array SourceStretch :=
  let last := stretches.back?.getD { first := 0, count := 0, place? := none }
  let first := last.first + last.count
  -- Hyphens that TeX has added stand between two letters that follow each other in the source.
  let before? := (stretches.findRev? (·.place?.isSome)).bind fun stretch => stretch.placeOf? (stretch.first + stretch.count - 1)
  let isMoving := place?.isNone || before? != place?
  let goesOn :=
    if place?.isNone then !stretches.isEmpty && last.place?.isNone
    else if isMoving then last.isMoving && last.placeOf? first == place?
    else last.place?.isSome && !last.isMoving
  -- The array changes in place, because nothing else has it any more.
  if goesOn then stretches.pop.push { last with count := last.count + 1 } else stretches.push { first, count := 1, place?, isMoving }

/-- Writes a page. -/
def write (stretches : Array SourceStretch) : SourcePage where
  bytes := (stretches.foldl (init := (ByteArray.empty, ({ file := 0, position := 0 } : SourcePlace))) fun (out, next) stretch =>
    let start (kind : Nat) : ByteArray := pushNumber (4 * stretch.count + kind) out
    match stretch.place? with
    | none => (start 3, next)
    | some place =>
      let { file, position } := place
      let after := { place with position := position + if stretch.isMoving then stretch.count else 1 }
      if !stretch.isMoving then (start 2, after)
      else if file == next.file then
        (pushNumber (if next.position ≤ position then 2 * (position - next.position) else 2 * (next.position - position) - 1) (start 0), after)
      else (pushNumber position (pushNumber file (start 1)), after)).1

/-- A source file, in which places are found by their lines. -/
structure SourceText where
  bytes : ByteArray
  /-- How many bytes come before each line. -/
  lines : Array Nat
  /-- How many characters start before each block of `blockSize` bytes. -/
  blocks : Array Nat
deriving Inhabited

namespace SourceText

def blockSize : Nat := 64

/-- Whether a byte is the first one of a character in UTF-8. -/
def startsCharacter (byte : UInt8) : Bool := byte &&& 0xC0 != 0x80

def ofBytes (bytes : ByteArray) : SourceText :=
  let (lines, blocks, _) := bytes.foldl (init := (#[0], #[], 0, 0)) fun (lines, blocks, size, length) byte =>
    (if byte == 10 then lines.push (size + 1) else lines, if size % blockSize == 0 then blocks.push length else blocks,
      size + 1, if startsCharacter byte then length + 1 else length)
  { bytes, lines, blocks }

def byteAt (text : SourceText) (index : Nat) : UInt8 := if h : index < text.bytes.size then text.bytes[index] else 0

/-- The index of the byte in a column of a line, which counts from 1. Behind a line that is the byte that ends it. -/
def indexOf (text : SourceText) (line column : Nat) : Nat :=
  let start := text.lines.getD (line - 1) text.bytes.size
  let stop := (text.lines[line]?.map (· - 1)).getD text.bytes.size
  min (start + column) stop

/-- How many characters come before the one that a byte belongs to. -/
def charactersBefore (text : SourceText) (index : Nat) : Nat := Id.run do
  let block := index / blockSize
  let mut count := text.blocks.getD block 0
  -- In most blocks, every character is one byte.
  if text.blocks.getD (block + 1) 0 == count + blockSize then return count + index % blockSize
  for index in [block * blockSize : index + 1] do
    if startsCharacter (text.byteAt index) then count := count + 1
  return count - 1

/-- The codes that hyphens have in the encodings of TeX's fonts for text. -/
def hyphens : List UInt8 := [45, 127, 173]

/-- The characters that are hyphens in words. -/
def wordHyphens : List UInt32 := [0x2D, 0xAD, 0x2010]

/-- Whether TeX has added the hyphen that was read at a byte. It adds one to the end of a line before a letter, which is
where that is read then, or at a `\-`. Babel has a `"-` that does the same. -/
def isAdded (text : SourceText) (index : Nat) : Bool :=
  let here := text.byteAt index
  let isBefore (mark : Char) : Bool := text.byteAt (index + 1) == mark.toUInt8
  let isAfter (mark : Char) : Bool := index > 0 && text.byteAt (index - 1) == mark.toUInt8
  here ≥ 128 || (97 ≤ here ||| 32 && here ||| 32 ≤ 122) || (here == '\\'.toUInt8 && isBefore '-') ||
    (here == '-'.toUInt8 && (isAfter '\\' || isAfter '"'))

/-- Whether a command shows a list of references. The package multibib makes some that start as `\bibliography` does. -/
def showsReferences (command : String) : Bool :=
  command.startsWith "bibliography" && !command.startsWith "bibliographystyle" ||
    ["printbibliography", "printbiblist", "printshorthands", "bibbysection", "bibbysegment", "bibbycategory", "putbib"].contains command

/-- How many characters come before each command that shows a list of references. -/
def lists (text : SourceText) : Array Nat := Id.run do
  let isLetter (index : Nat) : Bool := let small := text.byteAt index ||| 32; 97 ≤ small && small ≤ 122
  let mut found := #[]
  let mut next := 0
  for index in [0:text.bytes.size] do
    if next ≤ index && text.byteAt index == 0x5C then
      next := index + 2
      let letters := (List.range' (index + 1) 24).takeWhile isLetter
      if showsReferences (.ofList (letters.map fun index => Char.ofUInt8 (text.byteAt index))) then
        found := found.push (text.charactersBefore index)
  return found

end SourceText

/-- What goes on while the marks on a page are read. -/
structure Trace where
  stretches : Array SourceStretch := #[]
  /-- Where the next mark was read. -/
  file : Nat := 0
  line : Nat := 0
  column : Nat := 0
  /-- How many more marks there may be. Forms that show each other many times over could otherwise go on for ever. -/
  budget : Nat := 10000000

/-- Goes on to the next byte. -/
def Trace.move (trace : Trace) : Trace := { trace with column := trace.column + 1 }

/-- Takes in a glyph or a picture that was read where the trace is. -/
def Trace.show_ (trace : Trace) (files : Array SourceText) (isHyphen : Bool := false) : Trace :=
  let { stretches, file, line, column, budget } := trace
  let place? : Option SourcePlace := do
    let text ← files[file]?
    guard (line > 0)
    let index := text.indexOf line column
    guard !(isHyphen && text.isAdded index)
    return { file, position := text.charactersBefore index }
  { stretches := add stretches place?, file, line, column := column + 1, budget }

/-- Reads the marks of a page. A form is part of the page that shows it. -/
def Trace.read (files : Array SourceText) (forms : Std.HashMap Nat Tex.Page) :
    (depth : Nat) → Tex.Page → Trace → Trace
  | 0, _, trace => trace
  | depth + 1, page, trace => page.marks.foldl (init := trace) fun trace mark =>
    if trace.budget == 0 then trace
    else
      let trace := { trace with budget := trace.budget - 1 }
      match mark with
      | .source file line column => { trace with file, line, column }
      | .glyph _ code .. =>
        if code == 32 then
          -- A hidden space stands for whatever comes after the last letter in the source.
          let after? := trace.stretches.back?.bind fun stretch => stretch.placeOf? (stretch.first + stretch.count)
          { trace with stretches := add trace.stretches after? }.move
        else trace.show_ files (SourceText.hyphens.contains code)
      | .word _ _ _ { text, glyphs, .. } =>
        let { column, .. } := trace
        let columns := text.foldl (init := #[column]) fun columns char =>
          columns.push (columns.back! + (Char.ofNat char.toNat).utf8Size)
        let trace := glyphs.foldl (init := trace) fun trace { cluster, .. } =>
          { trace with column := columns.getD cluster column }.show_ files (SourceText.wordHyphens.contains (text.getD cluster 0))
        { trace with column := column + mark.sourceSize }
      | .image .. => trace.show_ files
      | .form object .. =>
        let { file, line, column, .. } := trace
        match forms[object]? with
        | some form => { Trace.read files forms depth form trace with file, line, column := column + 1 }
        | none => trace.move
      | .rule .. | .special .. => trace.move
      | _ => trace

/-- Where everything on the pages of a document was read. `texts` has the contents of its source files. -/
def ofDocument (document : Tex.Document) (texts : Array ByteArray) : Sources :=
  let files := texts.map SourceText.ofBytes
  let forms := document.extras.forms.foldl (init := {}) fun forms form => forms.insert form.object form.page
  { files := (document.sources.zip files).map fun (name, text) => { name, lists := text.lists }
    pages := document.pages.map fun page => write ((({} : Trace).read files forms (forms.size + 1) page).stretches) }

/-- Puts the ids and revisions of a project's files in place of their paths. A file that is not among them loses its name. -/
def identify (sources : Sources) (files : Std.HashMap String SourceFile) : Sources :=
  { sources with files := sources.files.map fun { name, lists, .. } => { files.getD name { name := "" } with lists } }

def encode (sources : Sources) : ByteArray :=
  let list {α : Type} (items : Array α) (bytes : α → ByteArray) (out : ByteArray) : ByteArray :=
    items.foldl (init := pushNumber items.size out) fun out item =>
      let bytes := bytes item
      pushNumber bytes.size out ++ bytes
  let file (file : SourceFile) : ByteArray :=
    file.lists.foldl (fun out place => pushNumber place out) (pushNumber file.lists.size (pushNumber file.revision .empty)) ++ file.name.toUTF8
  ByteArray.empty |> list sources.files file |> list sources.pages (·.bytes)

/-! ## Reading -/

/-- Reads what `encode` wrote. -/
def decode? (bytes : ByteArray) : Option Sources := do
  let (files, position) ← list 0
  let (pages, _) ← list position
  return { files := ← files.mapM file?, pages := pages.map SourcePage.mk }
where
  file? (bytes : ByteArray) : Option SourceFile := do
    let next := endOfNumber bytes 0
    let count := numberAt bytes next
    guard (count ≤ bytes.size)
    let (lists, next) := count.fold (init := (#[], endOfNumber bytes next)) fun _ _ (lists, next) =>
      (lists.push (numberAt bytes next), endOfNumber bytes next)
    return { name := ← String.fromUTF8? (bytes.extract next bytes.size), revision := numberAt bytes 0, lists }
  list (position : Nat) : Option (Array ByteArray × Nat) := do
    guard (position < bytes.size)
    items (numberAt bytes position) (endOfNumber bytes position) #[]
  items : (count position : Nat) → Array ByteArray → Option (Array ByteArray × Nat)
    | 0, position, found => some (found, position)
    | count + 1, position, found =>
      let start := endOfNumber bytes position
      let stop := start + numberAt bytes position
      if position < bytes.size && stop ≤ bytes.size then items count stop (found.push (bytes.extract start stop)) else none

end Sources

namespace SourcePage

open Sources (numberAt endOfNumber)

/-- Goes through the stretches of a page. -/
@[specialize]
def foldl {σ : Type} (page : SourcePage) (step : σ → SourceStretch → σ) (init : σ) : σ :=
  go page.bytes.size 0 0 0 0 init
where
  /-- `next` is the character after the one at which the last thing was read. -/
  go : (fuel at_ first file next : Nat) → σ → σ
    | 0, _, _, _, _, state => state
    | fuel + 1, at_, first, file, next, state =>
      let input := page.bytes
      if input.size ≤ at_ then state
      else
        let head := numberAt input at_
        let at_ := endOfNumber input at_
        let count := head / 4
        let moved (at_ file position : Nat) : σ :=
          go fuel at_ (first + count) file (position + count) (step state { first, count, place? := some { file, position } })
        if head % 4 == 0 then
          let shift := numberAt input at_
          moved (endOfNumber input at_) file (if shift % 2 == 0 then next + shift / 2 else next - (shift + 1) / 2)
        else if head % 4 == 1 then
          let at' := endOfNumber input at_
          moved (endOfNumber input at') (numberAt input at_) (numberAt input at')
        else if head % 4 == 2 then
          go fuel at_ (first + count) file next
            (step state { first, count, place? := some { file, position := next - 1 }, isMoving := false })
        else go fuel at_ (first + count) file next (step state { first, count, place? := none })

/-- Where a glyph or picture was read. For a hyphen that TeX has added, there is no such place. -/
def placeOf? (page : SourcePage) (number : Nat) : Option SourcePlace :=
  page.foldl (init := none) fun found stretch =>
    if stretch.first ≤ number && number < stretch.first + stretch.count then stretch.placeOf? number else found

end SourcePage

/-- What a page shows, by its number there. -/
structure Shown where
  page : Nat
  number : Nat
deriving BEq, Repr, Inhabited

/-- Some of a source file. -/
structure SourceRange where
  /-- Its index among `Sources.files`. -/
  file : Nat
  start : Nat
  stop : Nat
  /-- Where its first line starts. -/
  line : Nat := start

namespace Sources

/-- Glyphs and pictures that a page shows in a row and that were all read at one place. -/
structure Row where
  page : Nat
  first : Nat
  last : Nat
  /-- How far the place is from the one that was looked for. -/
  distance : Nat

/-- The better one of two rows: the closer one, or else the one on the earlier page, or else the later one there. Rows that
follow each other are one. The later one never comes from an earlier page. -/
def Row.orLater (row? : Option Row) (later : Row) : Row :=
  match row? with
  | none => later
  | some row =>
    if row.distance < later.distance || (row.distance == later.distance && row.page != later.page) then row
    else if row.distance == later.distance && later.first ≤ row.last + 2 then { row with last := later.last }
    else later

/-- What shows some of the source: the glyph or picture for the first of it that is on a page, and the one for the last. Each page
comes with where it is in the text that the page was made from, and one that does not have the file comes as `none`. If nothing shows it,
they show what comes from the last place before it on its line. For an argument, such as the name of a picture, that is its command. If
there is no such place either, it is the closest one. The title of a section can also be at the top of its pages, so what counts is the
first page that shows a place, and the last time that it does. -/
def shown? (pages : Array (Option (SourcePage × SourceRange))) : Option (Shown × Shown) := do
  let (first?, last?, near?) := pages.zipIdx.foldl (init := ((none : Option Row), (none : Option Row), (none : Option Row))) fun
    | found, (none, _) => found
    | found, (some (page, { file, start, stop, line }), index) => page.foldl (init := found) fun (first?, last?, near?) stretch =>
      match stretch.place?.filter (·.file == file) with
      | none => (first?, last?, near?)
      | some { position := low, .. } =>
        let high := if stretch.isMoving then low + stretch.count - 1 else low
        let row (position distance : Nat) : Row :=
          let (first, last) := if stretch.isMoving then (position - low, position - low) else (0, stretch.count - 1)
          { page := index, first := stretch.first + first, last := stretch.first + last, distance }
        let (next, to) := (max low start, min high (stop - 1))
        if start < stop && next ≤ to then
          (some (.orLater first? (row next (next - start))), some (.orLater last? (row to (stop - 1 - to))), near?)
        else
          let before := min high (start - 1)
          let elsewhere (distance : Nat) : Nat := start - line + 1 + distance
          let row := if low < start && line ≤ before then row before (start - before)
            else if high < start then row high (elsewhere (start - high))
            else row next (elsewhere (next - start))
          (first?, last?, some (.orLater near? row))
  let first ← first? <|> near?
  let last := match last? with
    | some last => if first.page < last.page || (first.page == last.page && first.last ≤ last.last) then last else first
    | none => first
  return ({ page := first.page, number := first.first }, { page := last.page, number := last.last })

end Sources

end Pdf

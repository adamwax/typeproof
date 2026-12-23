import Font.OpenType.FontName
import Font.OpenType.Word
import Std.Data.HashMap

namespace Tex

abbrev Scaled := Int

/-! What pdfTeX's primitives add to a PDF beyond glyphs and rules. Text that macros supply as raw PDF
stays bytes and is written unchanged. -/
namespace PdfTex

inductive Target where
  | name (name : ByteArray)
  | number (number : Nat)
  /-- `goto page n {view}`: `index` counts from zero and `view` is raw, such as `/Fit`. -/
  | page (index : Nat) (view : ByteArray)
deriving Inhabited

inductive Action where
  /-- `element` is raw: the destination in the document's structure, or empty. -/
  | goto (target : Target) (file : Option ByteArray := none) (newWindow : Option Bool := none) (element : ByteArray := .empty)
  | user (content : ByteArray)
deriving Inhabited

/-- One `\pdfannot`, or one line's worth of a `\pdfstartlink`. `(x, y)` is the lower left corner. -/
structure Annotation where
  object : Nat
  x : Scaled
  y : Scaled
  width : Scaled
  height : Scaled
  attributes : ByteArray := .empty
  /-- Present for links, whose raw `user` action carries its own `/Subtype`. -/
  action : Option Action := none
deriving Inhabited

inductive View where
  /-- `zoom` is in thousandths. -/
  | xyz (zoom : Option Nat := none)
  | fit
  | fitH
  | fitV
  | fitB
  | fitBH
  | fitBV
  /-- `(x, y)` is the lower left corner. -/
  | fitR (x y width height : Scaled)
deriving Inhabited

/-- `\pdfdest`. The target is a name or a number, never a page. -/
structure Destination where
  target : Target
  x : Scaled
  y : Scaled
  view : View := .xyz
  /-- With `struct`: the object that the destination becomes, and that of the structure element which it is in. -/
  element? : Option (Nat × Nat) := none
deriving Inhabited

/-- `\pdfoutline`, in document order. -/
structure Outline where
  action : Action
  /-- How many of the entries that follow are children; negative when they start folded. -/
  count : Int := 0
  /-- The raw content of a PDF string, without its parentheses. -/
  title : ByteArray
  attributes : ByteArray := .empty
deriving Inhabited

/-- `\pdfobj`. The engine lists only the objects that should reach the file. -/
structure RawObject where
  number : Nat
  content : ByteArray
  /-- Present for `\pdfobj stream`: the raw entries of its `attr`. -/
  stream : Option ByteArray := none
  /-- Whether `\pdfcompresslevel` was more than 0 when the object went to the PDF. -/
  compress : Bool := true
  /-- The file that it has the content of, by the name that a macro gave. -/
  file? : Option String := none
deriving Inhabited

inductive PageBox where
  | media
  | crop
  | bleed
  | trim
  | art
deriving Repr, BEq, Inhabited

inductive ImagePage where
  /-- Counts from one, as macros do. -/
  | number (number : Nat)
  | name (name : ByteArray)
deriving Inhabited

/-- `\pdfximage`. `file` is where TeX Live would say that the file is. Images of one file share it, so the writer reads it
once. -/
structure Image where
  object : Nat
  file : String
  data : ByteArray
  page : ImagePage := .number 1
  box : PageBox := .crop
  attributes : ByteArray := .empty
  colorSpace : Option Nat := none
  /-- Whether `\immediate` put it into the PDF at once. If it is a transparency group, pages then don't become one for it. -/
  isImmediate : Bool := false
  /-- Whether it is a PNG that pdfTeX copies into the PDF without unpacking it. The log says so. -/
  isCopied : Bool := false
  /-- How many pages had been shipped out when it was read. pdfTeX lets that decide which transparency group some have. -/
  pagesBefore : Nat := 0
deriving Inhabited

inductive FontMapChange where
  /-- The argument of `\pdfmapfile`, with its leading `+`, `-`, or `=` if it has one. -/
  | file (argument : String)
  | line (argument : String)
deriving Repr, BEq, Inhabited

/-- What macros want of a font in the PDF. -/
structure FontExtras where
  /-- `\pdffontattr`: raw entries for the font's dictionary. -/
  attributes : ByteArray := .empty
  /-- `\pdfincludechars`: codes whose glyphs the PDF gets even if no page shows them. -/
  characters : ByteArray := .empty
  /-- Whether `\pdfgentounicode` counts for the font. `\pdfnobuiltintounicode` takes it out. -/
  hasToUnicode : Bool := true
deriving BEq, Inhabited

end PdfTex

structure FontUse where
  name : String
  size : Scaled
  /-- Horizontal stretch in thousandths, from `\pdffontexpand`: 20 draws glyphs 2% wider. -/
  expansion : Int := 0
  /-- The widest gap beside a letter that is no space between words yet, unless the font has no spaces. -/
  shortGap? : Option Scaled := none
  extras : PdfTex.FontExtras := {}
deriving BEq, Inhabited

/-- An OpenType or TrueType font at one size, which XeTeX sets words in. Its glyphs have the same numbers and outlines in the PDF
as in the file. What the options change about them is done wherever a page draws them. -/
structure WordFont where
  /-- The path of the file. Fonts with the same path and number have the same glyphs. -/
  file : String
  data : ByteArray
  /-- Which font it is if the file has several, counted from 0. -/
  number : Nat := 0
  size : Scaled
  /-- Of these, `extend`, `slant`, `embolden`, `color` and `isVertical` say how glyphs are drawn. The others have had their
  effect once there is a `Word`. -/
  options : Font.OpenType.Options := {}
deriving Inhabited

/-- Positions are measured from the top left corner of the page, `y` downwards, so they include
`\pdfhorigin` and `\pdfvorigin` (or the DVI convention's one inch). -/
inductive Mark where
  /-- `(x, y)` is the left end of the glyph's baseline. -/
  | glyph (font : Nat) (code : UInt8) (x y : Scaled)
  /-- `(x, y)` is the left end of the word's baseline. The font is one of `Document.wordFonts`. A glyph that a document chose by
  its number is a word without a text. -/
  | word (font : Nat) (x y : Scaled) (word : Font.OpenType.Word)
  /-- `(x, y)` is the lower left corner. -/
  | rule (x y width height : Scaled)
  /-- `\pdfliteral`: raw PDF operators that run with the origin moved to `(x, y)`. -/
  | literal (x y : Scaled) (content : ByteArray)
  | special (x y : Scaled) (content : ByteArray)
  /-- `\pdfliteral page`: ends any text object and leaves the origin alone. -/
  | pageLiteral (content : ByteArray)
  /-- `\pdfliteral direct`: goes inside the current text object when there is one. -/
  | directLiteral (content : ByteArray)
  /-- `\pdfrefximage`, with its lower left corner at `(x, y)`. -/
  | image (object : Nat) (x y width height : Scaled)
  /-- `\pdfrefxform`, with its reference point at `(x, y)`. -/
  | form (object : Nat) (x y : Scaled)
  /-- `\pdffakespace`: a space that doesn't show, for programs that read the text. -/
  | hiddenSpace (x y : Scaled)
  /-- `\pdfinterwordspaceon` or `\pdfinterwordspaceoff`: whether each gap between words gets such a space from here on. -/
  | hiddenSpaces (isOn : Bool)
  /-- Where the next glyph, word, rule, image, form or `\special` was read: in `Document.sources[file]`, on a line that counts from 1, at
  a byte that counts from 0. Each one after that was read one byte further, or as many as a word has in UTF-8, until the next
  of these marks. Line 0 means that nobody knows. -/
  | source (file line column : Nat)
deriving Inhabited

/-- The literal that pdfTeX takes a special for if it starts with `pdf:` or `PDF:`. Other marks stay the same. -/
def Mark.asLiteral : Mark → Mark
  | .special x y content =>
    let after? (start : String) (text : ByteArray) : Option ByteArray :=
      let size := start.utf8ByteSize
      if text.extract 0 size == start.toUTF8 then some (text.extract size text.size) else none
    match (after? "pdf:" content).or (after? "PDF:" content) with
    | none => .special x y content
    | some operators =>
      match after? "page:" operators, after? "direct:" operators with
      | some operators, _ => .pageLiteral operators
      | none, some operators => .directLiteral operators
      | none, none => .literal x y operators
  | mark => mark

/-- How many bytes further than a mark the next one was read, or 0 for those that `Mark.source` gives no place. -/
def Mark.sourceSize : Mark → Nat
  | .glyph .. | .rule .. | .image .. | .form .. | .special .. => 1
  | .word _ _ _ { text, .. } => max 1 (text.foldl (init := 0) fun size char => size + (Char.ofNat char.toNat).utf8Size)
  | _ => 0

/-- Puts a `Mark.source` before each thing on a page. Marks that then replace the thing have its place. -/
def spreadSources (marks : Array Mark) : Array Mark := Id.run do
  if !marks.any (· matches .source ..) then return marks
  let mut (file, line, column) := (0, 0, 0)
  let mut spread := .emptyWithCapacity (2 * marks.size)
  for mark in marks do
    if let .source newFile newLine newColumn := mark then (file, line, column) := (newFile, newLine, newColumn)
    else
      let size := mark.sourceSize
      if size > 0 then spread := spread.push (.source file line column)
      spread := spread.push mark
      column := column + size
  return spread

/-- Undoes `spreadSources`: takes everything up to the next `Mark.source` as read at one place, and leaves only those marks
that are needed. -/
def gatherSources (marks : Array Mark) : Array Mark := Id.run do
  if !marks.any (· matches .source ..) then return marks
  let mut place := (0, 0, 0)
  let mut next? := none
  let mut gathered := .emptyWithCapacity marks.size
  for mark in marks do
    if let .source file line column := mark then place := (file, line, column)
    else
      let size := mark.sourceSize
      if size > 0 then
        let (file, line, column) := place
        if next? != some place then gathered := gathered.push (.source file line column)
        next? := some (file, line, column + size)
      gathered := gathered.push mark
  return gathered

structure Page where
  width : Scaled
  height : Scaled
  marks : Array Mark
  /-- The number `\pdfpageref` gave out, or 0 if no macro asked. -/
  object : Nat := 0
  annotations : Array PdfTex.Annotation := #[]
  destinations : Array PdfTex.Destination := #[]
  /-- `\pdfpageattr`, or the `attr` of a form. -/
  attributes : ByteArray := .empty
  /-- `\pdfpageresources`, or the `resources` of a form. -/
  resources : ByteArray := .empty
  /-- Whether `\pdfcompresslevel` was more than 0 when it was shipped out. -/
  compress : Bool := true
deriving Inhabited

namespace PdfTex

/-- `\pdfxform`: a box kept as a page of its own, `page.height` being its height plus depth. -/
structure Form where
  object : Nat
  page : Page
  depth : Scaled := 0
  /-- How many pages had been shipped out when `\immediate` put it into the PDF, if it did. -/
  pagesBefore? : Option Nat := none
deriving Inhabited

structure Extras where
  /-- Macros may have written any object number up to this one into raw text, so the writer numbers
  its own objects after it. -/
  objectCount : Nat := 0
  objects : Array RawObject := #[]
  images : Array Image := #[]
  forms : Array Form := #[]
  outlines : Array Outline := #[]
  openAction : Option Action := none
  info : ByteArray := .empty
  /-- When the job started, as PDF writes dates. `\pdfinfoomitdate` leaves it out. -/
  date : Option String := none
  catalog : ByteArray := .empty
  names : ByteArray := .empty
  trailer : ByteArray := .empty
  /-- What tells this file from all others. `\pdftrailerid{}` leaves it out. -/
  id : ByteArray := .empty
  pagesAttributes : ByteArray := .empty
  /-- The numbers in the PDF's names for fonts, by the names of the fonts, as far as pages and macros have asked for them. -/
  fontNumbers : Array (String × Nat) := #[]
  /-- The objects of fonts that macros refer to, by the names of the fonts. -/
  fontObjects : Array (String × Nat) := #[]
  fontMap : Array FontMapChange := #[]
  /-- `\pdfglyphtounicode`: a glyph name and its code points in hexadecimal. -/
  glyphToUnicode : Array (String × String) := #[]
  /-- `\pdfgentounicode`. -/
  generateToUnicode : Bool := false
  /-- `\pdfspacefont`: the font that hidden spaces come from in text whose own font has none. -/
  spaceFont : String := "pdftexspace"
  /-- `\pdfpkresolution`: how many pixels an inch has in fonts that are made of pixels. -/
  bitmapResolution : Nat := 600
  /-- `\pdfpkmode`: what Metafont calls the printer that such fonts are for, or empty if that depends on the resolution. -/
  bitmapMode : String := ""
  majorVersion : Nat := 1
  minorVersion : Nat := 7
  objectCompressLevel : Nat := 2
deriving Inhabited

end PdfTex

/-- Where something was read, as `Mark.source` says it. -/
structure MarkPlace where
  file : Nat := 0
  line : Nat := 0
  column : Nat := 0
deriving BEq, Hashable, Ord, Inhabited

/-- A letter that a TeX font does not have, so that nothing on a page stands for it. -/
structure LostLetter where
  /-- Its font in `Document.fonts`. -/
  font : Nat
  /-- Its number in Unicode, or its position in a font of at most 256 letters. -/
  char : UInt32
  place : MarkPlace
  isMath : Bool
deriving Inhabited

structure Document where
  fonts : Array FontUse
  /-- The fonts that words are set in. -/
  wordFonts : Array WordFont := #[]
  pages : Array Page
  extras : PdfTex.Extras := {}
  /-- The files of the project that `Mark.source` refers to, by their paths in it. -/
  sources : Array String := #[]
  /-- Where the command was read that has opened each of them. -/
  openers : Array MarkPlace := #[]
  /-- Where things on the pages were read in classes and packages of the project, by the places that `Mark.source` gives them. -/
  packagePlaces : Std.HashMap MarkPlace (Array MarkPlace) := {}
  lostLetters : Array LostLetter := #[]
  /-- Where characters were read that the OpenType fonts of their words do not have, by the character and the place that a page gives it. That
  counts the bytes from the start of the word. This has only those for which it is wrong. -/
  letterPlaces : Std.HashMap (UInt32 × MarkPlace) MarkPlace := {}
  /-- How much `\mag` enlarges it, in thousandths, if its pages have gone to a DVI file. Then its `\special`s are for `dvips`. -/
  dviMagnification? : Option Nat := none
deriving Inhabited

end Tex

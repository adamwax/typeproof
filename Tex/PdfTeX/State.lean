import Std.Data.HashMap
import Std.Data.HashSet
import Tex.Page
import Tex.PdfTeX.Random

/-!
# What pdfTeX's primitives have made so far

TeX's integers are all in the `Memory`. This is the rest: the text of objects, images, forms, and everything else that waits
for the PDF writer. Numbers are those that macros see.
-/

namespace Tex.PdfTex

/-- The operators of a color stack that are in effect, and those to go back to, the latest first. -/
structure ColorState where
  current : ByteArray
  saved : List ByteArray := []
deriving Inhabited

/-- One of the stacks that `\pdfcolorstack` works on. -/
structure ColorStack where
  onPages : ColorState
  /-- Forms have a state of their own, which goes on from one form to the next. -/
  inForms : ColorState := onPages
  /-- Whether the operators go inside a text object. -/
  isDirect : Bool := false
  /-- Whether every page starts with what is in effect. -/
  isForPages : Bool := false
deriving Inhabited

/-- What PDF starts every page with. -/
def black : ByteArray := "0 g 0 G".toUTF8

/-- Anything with an object number and a size, which is that of the box of a form, or what an image was scaled to. -/
structure Sized where
  object : Nat
  width : Int32
  height : Int32
  depth : Int32
deriving Inhabited

/-- A box that `\pdfxform` took. It is shipped out after the first page that refers to it. -/
structure WaitingForm where
  object : Nat
  box : Int32
  attributes : ByteArray := .empty
  resources : ByteArray := .empty
  /-- How many pages have been shipped out if `\immediate` puts it into the PDF now. -/
  pagesBefore? : Option Nat := none
deriving Inhabited

/-- A rectangle on the paper, measured from its top left corner. -/
structure Area where
  left : Tex.Scaled
  top : Tex.Scaled
  right : Tex.Scaled
  bottom : Tex.Scaled
deriving Inhabited

/-- A `\pdfstartlink` that has been shipped out and has not ended. -/
structure OpenLink where
  /-- How many boxes are around it. -/
  level : Int32
  /-- Its dimensions, which are running if they are up to the boxes that it is in. -/
  width : Int32
  height : Int32
  depth : Int32
  attributes : ByteArray
  action : Action
  /-- Which of the page's annotations is for its part in the current box, and the area of that part as if it had no margin
  and no macro had transformed the page. Both can still change. -/
  part : Option (Nat × Area) := none
deriving Inhabited

/-- What `\pdfsetmatrix` does to a page. It moves the point `(x, y)`, where `y` goes downwards, to
`(a * x + c * y + e, b * x + d * y + f)`. -/
structure Transform where
  a : Float := 1
  b : Float := 0
  c : Float := 0
  d : Float := 1
  e : Float := 0
  f : Float := 0
deriving Inhabited

/-- The parameters that count from the first thing that is written on. -/
structure Settled where
  output : Int32
  draftMode : Int32
  majorVersion : Int32
  minorVersion : Int32
deriving Inhabited

structure State where
  /-- What the PDF writer gets when the job ends, without what still waits. -/
  extras : Extras := {}
  settled? : Option Settled := none
  /-- What `\pdftrailerid` wants the `/ID` of the file to be made from. -/
  trailerId : Option ByteArray := none
  /-- Objects, images and forms that nothing in the output has referred to, by their numbers. -/
  waitingObjects : Std.HashMap Nat RawObject := {}
  waitingImages : Std.HashMap Nat Image := {}
  waitingForms : Std.HashMap Nat WaitingForm := {}
  /-- Forms that something in the output refers to, and that are shipped out next. -/
  neededForms : List WaitingForm := []
  /-- The objects that have their content. -/
  filledObjects : Std.HashSet Nat := {}
  /-- How many of the objects and images in `extras` have had their files named in the log. -/
  namedObjects : Nat := 0
  namedImages : Nat := 0
  /-- The forms in the order of their names, which are numbers from 1 on. -/
  forms : Array Sized := #[]
  images : Array Sized := #[]
  /-- The corners of the box of each image, in the order of `images`. -/
  imageBoxes : Array (Array Int32) := #[]
  /-- The images that are partly clear pictures, and those that are included pages with a transparency group. -/
  clearPictures : Std.HashSet Nat := {}
  groupedPages : Std.HashSet Nat := {}
  /-- Whether the last page or form becomes a transparency group for an image, and no included page has said yet which one. -/
  awaitsGroup : Bool := false
  colorStacks : Array ColorStack := #[{ onPages := { current := black }, isDirect := true, isForPages := true }]
  /-- The latest one is the first. -/
  openLinks : List OpenLink := []
  /-- Whether links go on in the boxes after the one that they started in. -/
  areLinksRunning : Bool := true
  /-- Whether the gaps between words get hidden spaces. -/
  hasHiddenSpaces : Bool := false
  /-- What macros want of the fonts, by their numbers. -/
  fontExtras : Std.HashMap Nat FontExtras := {}
  /-- The fonts whose files have been looked at because they could be virtual, and whether they are. -/
  checkedFonts : Std.HashMap Int32 Bool := {}
  /-- What has been done to the page, if anything. -/
  transform? : Option Transform := none
  /-- Where on the paper each `\pdfsave` was, and what had been done to the page there, the latest first. -/
  savedTransforms : List (Tex.Scaled × Tex.Scaled × Option Transform) := []
  /-- The objects of pages that macros refer to, by the numbers of the pages, which start from 1. -/
  pageObjects : Std.HashMap Nat Nat := {}
  /-- Whether a form is being shipped out rather than a page. -/
  isInForm : Bool := false
  /-- How high the page or form that is being shipped out is, before magnification. -/
  pageHeight : Tex.Scaled := 0
  /-- What is on the page that is being shipped out besides its marks. -/
  annotations : Array Annotation := #[]
  destinations : Array Destination := #[]
  /-- What the destinations so far are called. -/
  destinationNames : Std.HashSet String := {}
  /-- The objects of destinations in the document's structure, which have names of their own. -/
  elementObjects : Std.HashMap String Nat := {}
  /-- Commands that do nothing yet and that a warning has been given about. -/
  ignored : Std.HashSet Int32 := {}
  /-- Text that `\pdfmatch` found, whole and by groups, and where it was. -/
  matched : Array (Option (Nat × ByteArray)) := #[]
  /-- When `\pdfelapsedtime` was 0, in milliseconds. -/
  timerStart : Nat := 0
  randoms : Randoms := {}
deriving Inhabited

end Tex.PdfTex

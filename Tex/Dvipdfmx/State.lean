import Pdf.Geometry
import Pdf.Object
import Tex.PdfTeX.State

/-!
# What `\special`s have done so far

To XeTeX, a `\special` is only a text on the page. In TeX Live, the program `xdvipdfmx` makes the PDF afterwards, and takes these
texts for commands. Here the engine carries them out itself while it ships out a page, and the PDF writer gets the same from
it as from pdfTeX.
-/

namespace Tex.Dvipdfmx

open Pdf (Decimal Dict Object Rectangle)

/-- A colour as PDF's operators take it. Without a space of its own, one number is for gray, three are for red, green and
blue, and four for inks. -/
structure Color where
  parts : Array Decimal := #[⟨0, 0⟩]
  /-- The object of the colour's space, if macros made one. -/
  space? : Option Nat := none
deriving BEq, Inhabited

/-- The colours of lines and of areas. Letters are areas. -/
structure Colors where
  line : Color := {}
  area : Color := {}
deriving BEq, Inhabited

/-- One of the stacks that `pdfcolorstackinit` makes. -/
structure OperatorStack where
  current : ByteArray
  /-- What `pop` goes back to, the latest first. -/
  saved : List ByteArray := []
  /-- Whether the operators don't care where their origin is. -/
  isDirect : Bool := false
  /-- Whether every page starts with what is in effect. -/
  isForPages : Bool := false
deriving Inhabited

/-- What operators work with on a page. -/
structure Graphics where
  /-- Where their origin is on the paper, measured from its top left corner. -/
  originX : Scaled := 0
  originY : Scaled := 0
  /-- What has been done to the page, if anything. -/
  transform? : Option PdfTex.Transform := none
deriving Inhabited

/-- What the name of an object stands for. -/
inductive Meaning where
  /-- It has only been referred to. -/
  | unknown
  | object (object : Object)
  | annotation
  /-- An image or a form, with its area in PDF points. -/
  | drawing (isForm : Bool) (area : Rectangle)
deriving Inhabited

/-- An object with a name, such as `@this`. -/
structure NamedObject where
  number : Nat
  meaning : Meaning := .unknown
  /-- Whether nothing can be added to it any more. -/
  isClosed : Bool := false
deriving Inhabited

/-- An entry of the outline. -/
structure Bookmark where
  level : Int
  isOpen : Bool
  entries : Dict
deriving Inhabited

/-- What `pdf:dest` gives a name to. -/
structure Destination where
  name : ByteArray
  /-- The object of the page, and how to show it. -/
  place : Array Object
deriving Inhabited

/-- A `pdf:bann` whose `pdf:eann` is still to come. -/
structure OpenLink where
  /-- What the dictionaries of its annotations have. -/
  entries : Dict
  /-- The object of the first one, if macros gave it a name. -/
  object? : Option Nat
  /-- How many boxes were around the place where it started. -/
  level : Int32
  /-- Whether the page is in a box at that level now. Things outside such boxes don't belong to the link. -/
  isInside : Bool := true
  /-- How many of the page's marks have been looked at. -/
  seen : Nat
  /-- The area of its part in the current box, as the page shows it. -/
  area? : Option PdfTex.Area := none
deriving Inhabited

/-- What a link covers of the way between the things on the page. -/
structure Strut where
  /-- Without a height, it's as high as the current font is large. -/
  height? : Option Scaled := none
  depth : Scaled := 0
deriving Inhabited

/-- An annotation in a form. It gets onto a page only where something draws the form. -/
structure FormAnnotation where
  /-- Its place is measured from the reference point of the form. -/
  annotation : PdfTex.Annotation
  isLink : Bool
deriving Inhabited

/-- A `pdf:bxobj` whose `pdf:exobj` is still to come. -/
structure OpenForm where
  name : String
  /-- Where its reference point is on the paper. -/
  x : Scaled
  y : Scaled
  /-- What it takes up, measured from there in PDF points. -/
  area : Rectangle
  /-- What the page has besides the form. -/
  marks : Array Mark
  annotations : Array PdfTex.Annotation
  links : Array Nat
  resources : Dict
  graphics : Graphics
  savedGraphics : List Graphics
deriving Inhabited

structure State where
  colors : Colors := {}
  /-- What `pop` goes back to, the latest first. -/
  savedColors : List Colors := []
  stacks : Std.HashMap Nat OperatorStack := {}
  graphics : Graphics := {}
  savedGraphics : List Graphics := []
  /-- The colour of the paper from this page on. -/
  background? : Option Color := none
  objects : Std.HashMap String NamedObject := {}
  /-- What the resources of the page or form have. -/
  resources : Dict := {}
  /-- What macros add to the page's own dictionary, and what they add to the resources of every page from here on. -/
  page : Dict := {}
  pageResources : Dict := {}
  /-- Operators at the start and at the end of every page. -/
  pageStart : ByteArray := .empty
  pageEnd : ByteArray := .empty
  /-- What macros add to the dictionaries of the document. -/
  catalog : Dict := {}
  info : Dict := {}
  names : Dict := {}
  pages : Dict := {}
  /-- The entries of name trees such as `/EmbeddedFiles`. -/
  nameTrees : Std.HashMap String (Array (ByteArray × Object)) := {}
  trailerId? : Option Object := none
  majorVersion : Nat := 1
  minorVersion : Nat := 7
  bookmarks : Array Bookmark := #[]
  destinations : Array Destination := #[]
  link? : Option OpenLink := none
  /-- Whether what comes now belongs to the open link. -/
  areLinksOn : Bool := true
  /-- Without one, links only cover what is on the page. -/
  strut? : Option Strut := none
  /-- The links on the page, by their positions among its annotations. -/
  links : Array Nat := #[]
  /-- By how much links are larger than what they cover, in PDF points. What a page ends with counts for all of it. -/
  linkMargin : Float := 0
  /-- The latest one is the first. -/
  openForms : List OpenForm := []
  /-- The annotations in each form, by its object. -/
  formAnnotations : Std.HashMap Nat (Array FormAnnotation) := {}
  /-- The images so far, by their files and what macros want of them. -/
  images : Std.HashMap String (Nat × Rectangle) := {}
  /-- Whether the PDF has its streams compressed, and most of its objects in streams. -/
  isCompressed : Bool := true
  hasObjectStreams : Bool := true
  /-- What a warning has been given about. -/
  complaints : Std.HashSet String := {}
deriving Inhabited

end Tex.Dvipdfmx

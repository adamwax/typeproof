import Font.Type1.Viewer
import Pdf.Reader

/-! A PDF as the viewer needs it. -/

namespace Web

/-- A PDF that can be painted. Pages are read when they are asked for. -/
structure Book where
  /-- The width and height of each page, in points. -/
  sizes : Array (Float × Float)
  page : Nat → Pdf.Drawing
  /-- The fonts of some pages, as `Pdf.Known` has them. -/
  fonts : List Nat → Std.HashMap UInt64 Pdf.Face := fun _ => {}
  /-- Where the names lead that links go by. -/
  named? : String → Option Pdf.LinkTarget := fun _ => none
  /-- The data of its fonts, its pictures, and all else in it, by the `hash` of that. -/
  stream? : UInt64 → Option ByteArray := fun _ => none
  /-- Whether it leaves out data that nobody has found, so that it cannot be shown. -/
  lacksData : Thunk Bool := .pure false
deriving Inhabited

/-- Whether two pages look the same. A PDF may count its fonts and images in another way than the one before it. -/
def looksLike (page other : Pdf.Drawing) : Bool :=
  page.width == other.width && page.height == other.height && page.commands == other.commands &&
    page.glyphs.map (·.name) == other.glyphs.map (·.name) && page.images.map (·.name) == other.images.map (·.name)

namespace Book

/-- To unpack an image with this many pixels takes less than ten milliseconds, for which a page may stand still. -/
def mostUnpacked : Nat := 2 ^ 16

/-- Reads a PDF, or a page that comes without the `rest`, or says why that cannot be done. It takes less time if what is on its pages is
`known`. -/
def read (file : ByteArray) (known : Pdf.Known := {}) (rest : Pdf.Rest := {}) : Except String Book := do
  let reader ← Pdf.Reader.ofBytes file known rest mostUnpacked
  return {
    sizes := (Array.range reader.pages.size).map fun page =>
      let { width, height, .. } := reader.frame page
      (width, height)
    page := reader.draw
    fonts := reader.fontsOf
    named? := reader.named?
    stream? := reader.file.stream?
    lacksData := .mk fun _ => reader.file.lacksData }

/-- The same book with some other pages, each from a book of its own. They take the places of those with the same index, or come after
the last one if there is no gap. -/
def withPages (book : Book) (pages : Std.HashMap Nat Book) : Book :=
  if pages.isEmpty then book
  else
    let added := (List.range pages.size).takeWhile fun step => pages.contains (book.sizes.size + step)
    { book with
      sizes := (Array.range (book.sizes.size + added.length)).map fun index =>
        (pages[index]?.bind (·.sizes[0]?)).getD (book.sizes.getD index (0, 0))
      page := fun index => pages[index]?.elim (book.page index) (·.page 0)
      fonts := fun indexes =>
        let (own, others) := indexes.partition pages.contains
        (own.filterMap (pages[·]?)).foldl (fun fonts page => fonts.insertMany (page.fonts [0])) (book.fonts others) }

end Book

end Web

import Font.Pascal
import Font.Type1.Outline
import Std.Data.HashSet

/-! Cuts Type 1 fonts down to the glyphs that a document uses, and writes them for a PDF. -/

namespace Font

open PostScript
open Pdf (Decimal Encoding)

/-- A font program as the `FontFile` stream of a PDF. -/
structure FontFile where
  data : ByteArray
  /-- How many bytes come before the encrypted ones. The stream calls this `Length1`, and the number of
  the others `Length2`. Its `Length3` is 0. -/
  clearLength : Nat

namespace Type1

/-- A subroutine that only returns. -/
private def emptySubr : ByteArray := ⟨#[11]⟩

/-- The font with only the glyphs in `names`, those that they consist of, and `.notdef`. Subroutines that
are still in use keep their numbers. The first four always stay, because PostScript's own procedures for
flex and hint replacement count on them. -/
def subset (font : Type1) (names : Array String) : Except String Type1 := do
  let mut glyphs : Std.HashSet String := {}
  let mut subrs : Std.HashSet Nat := .ofList [0, 1, 2, 3]
  for name in names.push ".notdef" do
    if let some outcome := font.outline? name then
      let outline ← outcome
      glyphs := (glyphs.insert name).insertMany outline.parts
      subrs := subrs.insertMany outline.subrs
  let count := subrs.fold (fun count number => max count (number + 1)) 0
  return { font with
    encoding := font.encoding.map fun name => if glyphs.contains name then name else ""
    glyphs := font.glyphs.filter fun (name, _) => glyphs.contains name
    subrs := (font.subrs.extract 0 count).mapIdx fun number subr =>
      if subrs.contains number then subr else emptySubr }

/-- The font leaning by `slant` and then stretched by `extend`, as `SlantFont` and `ExtendFont` ask for in a
font map. The new name is the one pdfTeX would give it. -/
def reshape (font : Type1) (slant extend : Decimal) : Type1 :=
  let suffix (label : String) (value usual : Decimal) : String :=
    if value.toFloat == usual.toFloat then "" else s!"-{label}_{Pascal.round (1000 * value.toFloat)}"
  let suffix := suffix "Slant" slant 0 ++ suffix "Extend" extend 1
  if suffix.isEmpty then font
  else
    let degree := 3.141592653589793 / 180
    let lean := extend.toFloat * ((-font.italicAngle.toFloat * degree).tan + slant.toFloat)
    let m := font.matrix
    { font with
      name := font.name ++ suffix
      matrix := #v[extend * (m[0] + slant * m[1]), m[1], extend * (m[2] + slant * m[3]), m[3],
        extend * (m[4] + slant * m[5]), m[5]]
      italicAngle := { mantissa := Pascal.round (-10000 * lean.atan / degree), places := 4 } }

private def showEncoding (encoding : Encoding) : String :=
  let entries := encoding.mapIdx fun code name =>
    if name.isEmpty then "" else s!"dup {code} /{name} put\n"
  "256 array\n0 1 255 {1 index exch /.notdef put} for\n" ++ String.join entries.toList ++ "readonly"

/-- A charstring with its length and the names of the procedures that read and store it. -/
private def showCharstring (font : Type1) (read store : String) (charstring : ByteArray) : ByteArray :=
  let data := match font.padding with
    | none => charstring
    | some padding => Cipher.encrypt Cipher.charstringKey (⟨.replicate padding 0⟩ ++ charstring)
  bytes s!"{data.size} {read} " ++ data ++ bytes s!" {store}"

private def showPiece (font : Type1) : Piece → ByteArray
  | .text bytes => bytes
  | .name => bytes s!"/{font.name}"
  | .matrix => bytes s!"[{" ".intercalate (font.matrix.toList.map showNumber)}]"
  | .italicAngle => bytes (showNumber font.italicAngle)
  | .encoding => bytes (showEncoding font.encoding)
  | .subrs read store =>
    let start := bytes s!"{font.subrs.size} array"
    font.subrs.size.fold (init := start) fun number _ out =>
      out ++ bytes s!"\ndup {number} " ++ font.showCharstring read store font.subrs[number]
  | .glyphs read store =>
    let start := bytes s!"{font.glyphs.size} dict dup begin"
    font.glyphs.foldl (init := start) fun out (name, charstring) =>
      out ++ bytes s!"\n/{name} " ++ font.showCharstring read store charstring

def write (font : Type1) : FontFile :=
  let show_ (pieces : Array Piece) := pieces.foldl (init := .empty) fun out piece => out ++ font.showPiece piece
  let clearText := show_ font.clearText
  let privateText : ByteArray := ⟨.replicate 4 0⟩ ++ show_ font.privateText
  { data := clearText ++ Cipher.encrypt Cipher.privateKey privateText, clearLength := clearText.size }

end Type1

end Font

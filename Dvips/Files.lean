import Dvips.Special
import Net.Gzip
import Pdf.Bmp
import Ps.Convert
import Std.Data.HashMap
import Tex.Files

/-!
# The files that a document names

Figures and headers come from files. A figure of MetaPost only names the fonts of TeX that its letters are in.
-/

namespace Dvips

open Pdf.Syntax (byteAt skipWhile startsWith)

/-- A font that a figure shows letters in, as it names it. -/
structure FigureFont where
  name : String
  /-- In PostScript's points. -/
  size : String
deriving BEq

namespace FigureFont

/-- The font in a comment such as `%*Font: cmr10 9.96265 9.96265 20:80000000008`. -/
private def ofComment? (comment : ByteArray) : Option FigureFont :=
  match Special.words comment with
  | "%*Font:" :: name :: size :: _ => some { name, size }
  | _ => none

/-- The fonts in the comments at the beginning of a figure. -/
partial def inFigure (figure : ByteArray) (position : Nat := 0) (found : Array FigureFont := #[]) : Array FigureFont :=
  if byteAt figure position != '%'.toUInt8 then found
  else
    let isInLine (byte : UInt8) : Bool := byte != 10 && byte != 13
    let stop := skipWhile isInLine figure position
    let found := if startsWith figure position "%*Font:" then found ++ (ofComment? (figure.extract position stop)).toArray else found
    inFigure figure (skipWhile (!isInLine ·) figure stop) found

/-- The same as a font of a document. -/
def use (font : FigureFont) : Tex.FontUse where
  name := font.name
  size := (Pdf.Syntax.number? font.size.toUTF8 0).elim 0 fun (size, _) => match size with
    | .int size => size * 7227 * 65536 / 7200
    | .real { mantissa, places } => mantissa * 7227 * 65536 / (7200 * 10 ^ places)
    | _ => 0
  /- So the font counts as one that the document needs. -/
  extras := { characters := ⟨#[0]⟩ }

end FigureFont

/-- What a document takes from files. -/
structure Files where
  /-- The PostScript in them, or a picture, by the names that the document has for them. -/
  contents : Std.HashMap String ByteArray := {}
  /-- The names of those that are not there. -/
  missing : Array String := #[]
  /-- The names of figures that are not in PostScript, what they are, and how their names should end. -/
  disguised : Array (String × String × String) := #[]
  /-- The fonts that figures name, by the names of these. -/
  fonts : Std.HashMap String (Array FigureFont) := {}

namespace Files

def content (files : Files) (name : String) : ByteArray := files.contents.getD name .empty

/-- The PostScript in a file, which can be packed with `gzip`. -/
private def programIn (file : ByteArray) : ByteArray := Ps.programIn ((Net.gunzip? file (2 ^ 28)).getD file)

/-- Reads the files that `\special`s name. -/
def read (access : Tex.FileAccess) (specials : Array Special) : IO Files :=
  specials.foldlM (init := {}) fun files special => do
    let some name := special.file? | return files
    if files.contents.contains name || files.missing.contains name then return files
    let some file ← access.read name | return { files with missing := files.missing.push name }
    let content := if special matches .bitmap .. then (Pdf.Bmp.toPng? file).getD file else programIn file
    let isFigure := special matches .figure ..
    if let (true, some kind) := (isFigure, Ps.disguised? content) then
      return { files with contents := files.contents.insert name .empty, disguised := files.disguised.push (name, kind) }
    let fonts := if isFigure then FigureFont.inFigure content else #[]
    return { files with contents := files.contents.insert name content, fonts := if fonts.isEmpty then files.fonts else files.fonts.insert name fonts }

/-- What to tell people about files that are not there, and about those that only pdfLaTeX can show. -/
def complaints (files : Files) : Array String :=
  let missing := files.missing.qsortOrd.map fun name => s!"there is no file {name}, which the document asks for"
  missing ++ files.disguised.map fun (name, kind, ending) =>
    let path := System.FilePath.mk name
    if (path.extension.getD "").toLower.replace "jpeg" "jpg" == ending then s!"LaTeX cannot show {name}, because it is {kind}. Compile with pdfLaTeX"
    else s!"{name} is really {kind}. Rename it to {path.withExtension ending} and compile with pdfLaTeX"

end Files

end Dvips

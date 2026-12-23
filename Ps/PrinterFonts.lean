import Font.Type1.Program
import Pdf.StandardFonts

/-! The fonts that programs may expect a printer to have, and what stands in for any other font that a file only names. -/

namespace Ps

structure PrinterFont where
  name : String
  /-- The file in which TeX Live has outlines like those of the font. -/
  file : String
  /-- The font that every viewer of PDFs has and that comes nearest, and how wide this one is next to it. -/
  standard : String
  stretch : Float := 1
deriving BEq, Inhabited

/-- Fonts that belong together, upright, bold, slanted, and both. -/
structure FontFamily where
  /-- What a font's name has in it, in lower case, if this family can stand in for it. -/
  words : List String
  fonts : Vector PrinterFont 4

namespace PrinterFont

/-- The fonts that all viewers know, in the order of a family. -/
def timesLike : Vector String 4 := #v["Times-Roman", "Times-Bold", "Times-Italic", "Times-BoldItalic"]
def helveticaLike : Vector String 4 := #v["Helvetica", "Helvetica-Bold", "Helvetica-Oblique", "Helvetica-BoldOblique"]
def courierLike : Vector String 4 := #v["Courier", "Courier-Bold", "Courier-Oblique", "Courier-BoldOblique"]

def family (words : List String) (names files standards : Vector String 4) (stretch : Float := 1) : FontFamily where
  words
  fonts := .ofFn fun style => { name := names[style], file := files[style] ++ ".pfb", standard := standards[style], stretch }

def symbol : PrinterFont := { name := "Symbol", file := "usyr.pfb", standard := "Symbol" }
def dingbats : PrinterFont := { name := "ZapfDingbats", file := "uzdr.pfb", standard := "ZapfDingbats" }

def helvetica : FontFamily :=
  family ["helvetica", "arial", "sans"] helveticaLike #v["uhvr8a", "uhvb8a", "uhvro8a", "uhvbo8a"] helveticaLike

/-- All families. The first one that has a word of a font's name stands in for it, and Helvetica for all others. Some words are
from the names that URW gave to its copies. -/
def families : List FontFamily := [
  family ["narrow", "cond"] #v["Helvetica-Narrow", "Helvetica-Narrow-Bold", "Helvetica-Narrow-Oblique", "Helvetica-Narrow-BoldOblique"]
    #v["uhvr8ac", "uhvb8ac", "uhvro8ac", "uhvbo8ac"] helveticaLike 0.82,
  family ["courier", "mono", "nimbusmon", "typewriter", "consol", "fixed", "terminal"] courierLike #v["ucrr8a", "ucrb8a", "ucrro8a", "ucrbo8a"] courierLike,
  helvetica,
  family ["avantgarde", "gothic", "futura"] #v["AvantGarde-Book", "AvantGarde-Demi", "AvantGarde-BookOblique", "AvantGarde-DemiOblique"]
    #v["uagk8a", "uagd8a", "uagko8a", "uagdo8a"] helveticaLike,
  family ["palatino", "palladio", "antiqua", "p052"] #v["Palatino-Roman", "Palatino-Bold", "Palatino-Italic", "Palatino-BoldItalic"]
    #v["uplr8a", "uplb8a", "uplri8a", "uplbi8a"] timesLike,
  family ["bookman"] #v["Bookman-Light", "Bookman-Demi", "Bookman-LightItalic", "Bookman-DemiItalic"]
    #v["ubkl8a", "ubkd8a", "ubkli8a", "ubkdi8a"] timesLike,
  family ["century", "schlbk", "schoolbook", "c059"]
    #v["NewCenturySchlbk-Roman", "NewCenturySchlbk-Bold", "NewCenturySchlbk-Italic", "NewCenturySchlbk-BoldItalic"]
    #v["uncr8a", "uncb8a", "uncri8a", "uncbi8a"] timesLike,
  family ["chancery", "z003"] (.replicate 4 "ZapfChancery-MediumItalic") (.replicate 4 "uzcmi8a") (.replicate 4 "Times-Italic"),
  family ["times", "roman", "romno9", "serif", "garamond", "georgia", "minion", "cambria", "book"] timesLike
    #v["utmr8a", "utmb8a", "utmri8a", "utmbi8a"] timesLike]

/-- The printer's font that comes nearest to one that a program asks for. -/
def nearest (name : String) : PrinterFont :=
  let lower := name.toLower
  let mentions (words : List String) : Bool := words.any fun word => (lower.splitOn word).length > 1
  if mentions ["dingbat", "d050000l"] then dingbats
  else if lower.startsWith "symbol" || lower.startsWith "standardsym" then symbol
  else
    let isBold := mentions ["bold", "black", "heavy", "demi", "medi"]
    let isSlanted := mentions ["ital", "obli", "slant", "kursiv"]
    let { fonts, .. } := (families.find? fun family => mentions family.words).getD helvetica
    if isBold then if isSlanted then fonts[3] else fonts[1]
    else if isSlanted then fonts[2] else fonts[0]

def all : Array PrinterFont := #[symbol, dingbats] ++ families.toArray.flatMap fun family => family.fonts.toArray

def byName : Std.HashMap String PrinterFont := all.foldl (init := {}) fun fonts font => fonts.insert font.name font

/-- The printer's fonts that a program names, so that their files can be read before it runs. -/
partial def mentioned (program : ByteArray) : Array PrinterFont :=
  go 0 #[]
where
  go (position : Nat) (found : Array PrinterFont) : Array PrinterFont :=
    let slash := Pdf.Syntax.skipWhile (· != 47) program position
    if slash ≥ program.size then found
    else
      let first := Pdf.Syntax.byteAt program (slash + 1)
      if first < 65 || first > 90 then go (slash + 1) found
      else
        let stop := Pdf.Syntax.skipWhile Pdf.Syntax.isRegular program (slash + 1)
        let font? := if stop - slash > 40 then none else byName[Pdf.Syntax.latin1 (program.extract (slash + 1) stop)]?
        match font? with
        | some font => go stop (if found.any (·.name == font.name) then found else found.push font)
        | none => go stop found

/-- The name by which the widths of a standard font are kept. Slanting does not change them. -/
def widthsName (standard : String) : String :=
  if standard.startsWith "Helvetica-Bold" then "Helvetica-Bold" else if standard.startsWith "Helvetica" then "Helvetica" else standard

/-- The glyphs of a standard font with their widths. Those of Courier are all alike. -/
def standardGlyphs (standard : String) : Std.HashMap String Nat :=
  let widths := Pdf.StandardFonts.widths.get
  if standard.startsWith "Courier" then (widths.getD "Helvetica" {}).map fun _ _ => 600
  else widths.getD (widthsName standard) {}

/-- The box around all glyphs of a standard font, from the same files of Adobe's as `Pdf/standardwidths.txt`. -/
def standardBox (standard : String) : Array Int :=
  if standard.startsWith "Courier" then #[-23, -250, 715, 805]
  else if standard.startsWith "Helvetica" then #[-170, -228, 1003, 962]
  else if standard == "Symbol" then #[-180, -293, 1090, 1010]
  else if standard == "ZapfDingbats" then #[-1, -143, 981, 820]
  else #[-168, -218, 1000, 935]

end PrinterFont

/-! ## What programs get from outside -/

inductive Need where
  /-- The outlines of a printer's font. -/
  | outlines (font : PrinterFont)
  /-- A file, by the name that the program has for it. -/
  | file (name : String)
deriving BEq, Inhabited

/-- What was looked for in vain is there as `none`. -/
structure Supplies where
  /-- The outlines of the printer's fonts, by the names of the fonts. -/
  outlines : Std.HashMap String (Option Font.Type1) := {}
  /-- The fonts that a document brings along, by their names. -/
  fonts : Std.HashMap String Font.Type1 := {}
  /-- Files, by the names that the program has for them. Without this it cannot read any. -/
  files? : Option (Std.HashMap String (Option ByteArray)) := none

/-- Gets what a program needs. `read` finds files, among them those that TeX Live has for the printer's fonts. -/
def Need.find (need : Need) (read : String → IO (Option ByteArray)) : IO (Supplies → Supplies) := do
  match need with
  | .outlines font =>
    let found := (← read font.file).bind (Font.Type1.parse · |>.toOption)
    return fun supplies => { supplies with outlines := supplies.outlines.insert font.name found }
  | .file name =>
    let found ← read name
    return fun supplies => { supplies with files? := supplies.files?.map (·.insert name found) }

end Ps

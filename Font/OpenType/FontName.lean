import Font.OpenType.Identifiers

/-!
# Names of fonts

XeTeX takes a whole description of a font where TeX has a file's name: `\font\x="TeX Gyre Pagella/B:script=latn;+smcp" at 10pt`.
-/

namespace Font.OpenType

/-- Where a font is to be found. -/
inductive FontSource where
  /-- In a file, whose name is in brackets. It can hold several fonts, which are numbered from 0. -/
  | file (name : String) (number : Nat)
  /-- By a name that the font has for itself or for its family. -/
  | name (name : String)
deriving BEq, Inhabited, Repr

/-- The name of a font as a document writes it between quotation marks. -/
structure FontName where
  source : FontSource
  /-- What stands between a slash and the options: `B`, `I` and `BI` for a bold or an italic font of the family, `S=` with
  the size that the font should be drawn for, and `OT`, `ICU`, `AAT` or `GR` for what is to shape the text. -/
  variant : String
  /-- What follows the colon. -/
  options : String
deriving BEq, Inhabited, Repr

namespace FontName

/-- The text before the first of some characters, and what follows it. -/
private def split (text : List Char) (isEnd : Char → Bool) : List Char × List Char :=
  let (first, rest) := text.span (!isEnd ·)
  (first, rest.drop 1)

def parse (text : String) : FontName :=
  match text.toList with
  | '[' :: rest =>
    let (inside, rest) := split rest (· == ']')
    let (variant, options) := split rest (· == ':')
    let (file, number) := split inside (· == ':')
    { source := .file (.ofList file) (((String.ofList (number.takeWhile (·.isDigit))).toNat?).getD 0)
      variant := .ofList (variant.dropWhile (· == '/')), options := .ofList options }
  | text =>
    let (name, options) := split text (· == ':')
    let (name, variant) := split name (· == '/')
    { source := .name (.ofList name), variant := .ofList variant, options := .ofList options }

end FontName

/-- What the options after a font's name ask for. -/
structure Options where
  /-- The script, by its name in OpenType, or 0 if it's not given. -/
  script : Tag := 0
  /-- The language, by its name in OpenType, or 0. -/
  language : Tag := 0
  /-- The features to switch on, with 1 or with the number of the form that is wanted, and off, with 0. -/
  features : Array (Tag × UInt32) := #[]
  /-- The name of the file that says how characters are replaced before the font sees them, such as `tex-text`. -/
  mapping : Option String := none
  /-- How much wider the glyphs are drawn. -/
  extend : Float32 := 1
  /-- How far the glyphs lean to the right, as a part of their height. -/
  slant : Float32 := 0
  /-- How wide the line is that is drawn along the edges of the glyphs, in hundredths of the font's size. -/
  embolden : Float32 := 0
  /-- What is added between glyphs, in hundredths of the font's size. -/
  letterspace : Float32 := 0
  /-- Two hexadecimal digits each for red, green, blue, and how opaque it is. -/
  color : Option UInt32 := none
  /-- Whether text runs from top to bottom. A page has it turned, so that it runs from left to right there. -/
  isVertical : Bool := false
  /-- The options that mean nothing, for a warning. -/
  unknown : Array String := #[]
deriving BEq, Inhabited, Repr

namespace Options

/-- Reads a number as far as it goes. -/
def number (text : List Char) : Float :=
  let digit (char : Char) : Float := (char.toNat - '0'.toNat).toFloat
  let (isNegative, text) := match text.dropWhile fun char => char == ' ' || char == '\t' with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | text => (false, text)
  let (whole, rest) := text.span (·.isDigit)
  let value := whole.foldl (init := 0) fun value char => value * 10 + digit char
  let decimals := if rest.head? == some '.' then (rest.drop 1).takeWhile (·.isDigit) else []
  let (value, _) := decimals.foldl (init := (value, 10)) fun (value, unit) char => (value + digit char / unit, unit * 10)
  if isNegative then -value else value

/-- Reads a colour of six or eight digits. Without the last two, nothing shines through. -/
private def color? (text : List Char) : Option UInt32 :=
  let digits := text.map fun char => if char.toNat < 128 then Pdf.Syntax.hexValue? char.toNat.toUInt8 else none
  let digits := ((digits.takeWhile (·.isSome)).filterMap id).take 8
  let value := digits.foldl (init := (0 : UInt32)) fun value digit => value * 16 + digit.toUInt32
  match digits.length with
  | 6 => some (value * 256 + 255)
  | 8 => some value
  | _ => none

private def tagOf (name : List Char) : Tag :=
  if name.isEmpty then 0 else tag (.ofList name)

/-- Reads a feature to switch on. `+salt=0` is the first of several forms, as `+salt` is. -/
private def feature (text : List Char) : Tag × UInt32 :=
  let (name, value) := text.span (· != '=')
  let value := value.drop 1
  let isNegative := value.head? == some '-'
  let digits := (if isNegative then value.drop 1 else value).takeWhile (·.isDigit)
  let count := ((String.ofList digits).toNat?.getD 0).toUInt32
  (tagOf name, if isNegative && count != 0 then 0 - count else count + 1)

private def add (options : Options) (text : String) : Options :=
  let value? (name : String) : Option (List Char) := (text.dropPrefix? s!"{name}=").map (·.toString.toList)
  let changed? : Option Options :=
    if let some script := value? "script" then some { options with script := tagOf script }
    else if let some language := value? "language" then some { options with language := tagOf language }
    else if (value? "shaper").isSome then some options
    else if let some mapping := value? "mapping" then some { options with mapping := some (.ofList mapping) }
    else if let some extend := value? "extend" then some { options with extend := (number extend).toFloat32 }
    else if let some slant := value? "slant" then some { options with slant := (number slant).toFloat32 }
    else if let some embolden := value? "embolden" then some { options with embolden := (number embolden).toFloat32 }
    else if let some letterspace := value? "letterspace" then some { options with letterspace := (number letterspace).toFloat32 }
    else if let some color := value? "color" then (color? color).map ({ options with color := some · })
    else match text.toList with
      | '+' :: rest => some { options with features := options.features.push (feature rest) }
      | '-' :: rest => some { options with features := options.features.push (tagOf rest, 0) }
      | _ => if text.trimAsciiEnd.toString == "vertical" then some { options with isVertical := true } else none
  changed?.getD { options with unknown := options.unknown.push text }

/-- Reads options that are separated by semicolons, commas or colons. -/
def parse (text : String) : Options :=
  (text.split fun char => char == ';' || char == ',' || char == ':').toList.foldl (init := {}) fun options part =>
    let part := (part.dropWhile fun char => char == ' ' || char == '\t').toString
    if part.isEmpty then options else options.add part

end Options

end Font.OpenType

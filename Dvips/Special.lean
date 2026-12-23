import Pdf.Serialize
import Tex.Page

/-!
# What `\special`s say to `dvips`

Documents draw with these texts, because `dvips` hands most of them on as PostScript. Others name files, set colours, or say how large the
paper is. The manual of `dvips` has all of them except for those of `tpic` and emTeX, which are older, and for a few that only other
programs had.
-/

namespace Dvips

open Pdf.Syntax (byteAt isSpace latin1 number? skipWhile startsWith)
open Tex (Scaled)

/-! ## Commands that draw without PostScript -/

/-- How a line is drawn. Lengths are in inches. -/
inductive Stroke where
  | solid
  | dashed (dash : Float)
  | dotted (gap : Float)
  /-- Only what it surrounds shows. -/
  | hidden

/-- A command of `tpic`, which `eepic` writes too. Lengths are in inches, and count from the place of the command that draws, downwards.
Angles are in radians, clockwise from the right. -/
inductive Tpic where
  | width (width : Float)
  | point (x y : Float)
  | path (stroke : Stroke)
  /-- A smooth curve that takes its points for a guide. -/
  | spline (stroke : Stroke)
  | arc (x y across down start stop : Float) (stroke : Stroke)
  /-- Fills what the next command surrounds, from 0 for black to 1 for white. Without a number it takes that of the last texture. -/
  | shade (gray? : Option Float)
  /-- Sets that for all commands that follow and do not say how dark something is. -/
  | texture (gray : Float)

/-- A command of emTeX. -/
inductive Em where
  | width (width : Scaled)
  | moveTo
  | lineTo
  | point (number : Nat)
  | line (first last : Nat) (width? : Option Scaled)

/-- What a `\special` asks for. -/
inductive Special where
  /-- PostScript as it is. PostScript's current point goes to the place of the `\special` before that, and again after it, if it says so. -/
  | code (text : ByteArray) (before after : Bool)
  /-- PostScript from a file, as it is. -/
  | codeFile (name : String)
  /-- PostScript for a drawing with its origin where the `\special` is and with points as units. It cannot change what comes after it. -/
  | drawing (text : ByteArray)
  /-- The same from a file, with what `special.pro` has to know about that. -/
  | figure (name settings : String)
  /-- A picture in BMP, which hangs from the place. -/
  | bitmap (name : String) (size? : Option (Scaled × Scaled))
  /-- PostScript that comes before all pages. -/
  | header (text : ByteArray)
  /-- The same from a file, with something in front of it and behind it. -/
  | headerFile (name : String) (before after : ByteArray := .empty)
  | paper (width height : Scaled)
  | landscape
  /-- The colour of the paper from this page on, as PostScript. -/
  | background (color : ByteArray)
  | setColor (color : ByteArray)
  | pushColor (color : ByteArray)
  | popColor
  | tpic (command : Tpic)
  | em (command : Em)
  /-- It is for other programs. -/
  | other

namespace Special

/-! ## Words and numbers -/

/-- The words of a text, with a comma as good as a blank. -/
def words (text : ByteArray) : List String :=
  ((latin1 text).split fun letter => letter.isWhitespace || letter == ',').toList.filterMap fun word =>
    if word.isEmpty then none else some word.copy

private def float? (word : String) : Option Float :=
  (number? word.toUTF8 0).bind fun (value, _) => value.toFloat?

/-- The units of lengths, in points. -/
private def units : List (String × Float) := [("pt", 1), ("in", 72.27), ("cm", 72.27 / 2.54), ("mm", 72.27 / 25.4), ("bp", 72.27 / 72), ("pc", 12),
  ("dd", 1238 / 1157), ("cc", 12 * 1238 / 1157), ("sp", 1 / 65536)]

/-- A length such as `8.5in` or `10truept`. -/
private def length? (word : String) : Option Scaled := do
  let unit := (word.dropWhile fun letter => !letter.isAlpha).copy
  let points := (units.lookup ((unit.dropPrefix? "true").elim unit (·.copy))).getD 1
  return (65536 * points * (← float? word)).round.toInt64.toInt

/-! ## Colours -/

/-- PostScript for a colour. It can be written as such after a quotation mark. Otherwise it is a name, which PostScript knows from
`color.pro`, or a model and numbers for that. -/
private def colorOf (text : ByteArray) : ByteArray :=
  let start := skipWhile isSpace text 0
  if byteAt text start == '"'.toUInt8 then text.extract (start + 1) text.size
  else match words text with
    | [] => .empty
    | [name] => name.toUTF8
    | model :: parts => (" ".intercalate (parts ++ [s!"TeXcolor{model}"])).toUTF8

private def readColor (text : ByteArray) : Special :=
  let start := skipWhile isSpace text 0
  let after (word : String) : ByteArray := text.extract (start + word.utf8ByteSize) text.size
  if startsWith text start "push" then .pushColor (colorOf (after "push"))
  else if startsWith text start "pop" then .popColor
  else .setColor (colorOf text)

/-! ## Files -/

/-- Where the brace that is open closes. -/
private def closingBrace (text : ByteArray) (position : Nat) (depth : Nat := 0) : Nat :=
  if h : position < text.size then
    if text[position] == '{'.toUInt8 then closingBrace text (position + 1) (depth + 1)
    else if text[position] == '}'.toUInt8 then if depth == 0 then position else closingBrace text (position + 1) (depth - 1)
    else closingBrace text (position + 1) depth
  else position
termination_by text.size - position

/-- The settings in a text such as `psfile="a b.eps" llx=0 clip` or `header={a.pro} pre={/a 1 def}`. -/
private partial def settings (text : ByteArray) (position : Nat := 0) (found : List (String × ByteArray) := []) : List (String × ByteArray) :=
  let start := skipWhile isSpace text position
  if text.size ≤ start then found.reverse
  else
    let stop := skipWhile (fun byte => !isSpace byte && byte != '='.toUInt8) text start
    let key := latin1 (text.extract start stop)
    let equals := skipWhile isSpace text stop
    if byteAt text equals != '='.toUInt8 then settings text (max stop (start + 1)) ((key, .empty) :: found)
    else
      let first := skipWhile isSpace text (equals + 1)
      let opening := byteAt text first
      let isQuoted := opening == '"'.toUInt8 || opening == '\''.toUInt8
      let inner := if isQuoted || opening == '{'.toUInt8 then first + 1 else first
      let last := if isQuoted then skipWhile (· != opening) text inner
        else if inner > first then closingBrace text inner
        else skipWhile (!isSpace ·) text inner
      settings text (last + (inner - first)) ((key, text.extract inner last) :: found)

/-- The name of a file, which can have blanks around it. -/
private def fileName (text : ByteArray) : String := (latin1 text).trimAscii.copy

/-- The settings of a figure that are numbers. -/
private def measures : List String :=
  ["hoffset", "voffset", "hsize", "vsize", "hscale", "vscale", "angle", "llx", "lly", "urx", "ury", "rwi", "rhi"]

/-- What `special.pro` has to know about a figure, from its settings. -/
private def commands (settings : List (String × ByteArray)) : String :=
  String.join <| settings.filterMap fun (key, value) =>
    let key := key.toLower
    if key == "clip" then some "@clip "
    else if !measures.contains key then none
    else (number? value 0).map fun (number, _) => s!"{latin1 (Pdf.Serialize.object number .empty)} @{key} "

/-- Whether a word is the name of a file with a figure. MetaPost numbers its files. -/
private def isFigure (word : String) : Bool :=
  match (System.FilePath.mk word).extension with
  | some ending => ["eps", "ps", "epsi", "epsf", "mps"].contains ending || !ending.isEmpty && ending.all Char.isDigit
  | none => false

/-- A figure, if the text names a file for one. -/
private def figure? (text : ByteArray) : Option Special := do
  let settings := settings text
  if let some (_, name) := settings.find? (·.1.toLower == "psfile") then return .figure (fileName name) (commands settings)
  let (name, value) :: rest := settings | none
  guard (value.isEmpty && isFigure name)
  return .figure name (commands rest)

/-- Reads what comes after `header`: the name of a file, with or without an equals sign before it, or that and `pre={...} post={...}`. -/
private def readHeader (text : ByteArray) : Special :=
  let start := skipWhile (fun byte => isSpace byte || byte == '='.toUInt8) text 0
  let settings := settings ("header=".toUTF8 ++ text.extract start text.size)
  let find (key : String) : ByteArray := (settings.lookup key).getD .empty
  .headerFile (fileName (find "header")) (find "pre") (find "post")

/-! ## Older commands -/

/-- How dark a texture is, whose black dots are the bits of hexadecimal digits. -/
private def grayOf (texture : List String) : Float :=
  let digits := (texture.flatMap String.toList).filterMap fun digit => Pdf.Syntax.hexValue? digit.toUInt8
  let dots := digits.foldl (init := 0) fun dots digit => dots + ((List.range 4).filter (digit.toNat.testBit ·)).length
  if digits.isEmpty then 0.5 else 1 - dots.toFloat / (4 * digits.length).toFloat

private def tpic? (words : List String) : Option Tpic := do
  let name :: arguments := words | none
  let numbers := arguments.filterMap float?
  let inches (value : Float) : Float := value / 1000
  let stroke (dash : Float) : Stroke := if dash > 0 then .dashed dash else if dash < 0 then .dotted (-dash) else .solid
  match name, numbers with
  | "pn", [width] => some (.width (inches width))
  | "pa", [x, y] => some (.point (inches x) (inches y))
  | "fp", _ => some (.path .solid)
  | "ip", _ => some (.path .hidden)
  | "da", dash :: _ => some (.path (stroke dash))
  | "dt", gap :: _ => some (.path (stroke (-gap)))
  | "sp", _ => some (.spline (stroke (numbers.headD 0)))
  | "ar", [x, y, across, down, start, stop] => some (.arc (inches x) (inches y) (inches across) (inches down) start stop .solid)
  | "ia", [x, y, across, down, start, stop] => some (.arc (inches x) (inches y) (inches across) (inches down) start stop .hidden)
  | "sh", _ => some (.shade (numbers.head?.map (1 - ·)))
  | "wh", _ => some (.shade (some 1))
  | "bk", _ => some (.shade (some 0))
  | "tx", _ => some (.texture (grayOf arguments))
  | _, _ => none

/-- The number of a point, which can have an `h` or a `v` behind it for how lines end there. -/
private def pointNumber (word : String) : Nat := ((Pdf.Syntax.natural? word.toUTF8 0).map (·.1)).getD 0

private def readEm (text : ByteArray) : Special :=
  match words text with
  | ["linewidth", width] => (length? width).elim .other fun width => .em (.width width)
  | "moveto" :: _ => .em .moveTo
  | "lineto" :: _ => .em .lineTo
  | "point" :: number :: _ => .em (.point (pointNumber number))
  | "line" :: first :: last :: width => .em (.line (pointNumber first) (pointNumber last) (width.head?.bind length?))
  | "graph" :: name :: size => .bitmap name <| match size.filterMap length? with
    | [width, height] => some (width, height)
    | _ => none
  | _ => .other

/-! ## Reading -/

private def readCode (text : ByteArray) : Special :=
  let plotfile := " plotfile "
  if !startsWith text 0 plotfile then .code text true true
  else match settings ("plotfile=".toUTF8 ++ text.extract plotfile.utf8ByteSize text.size) with
    | (_, name) :: _ => .codeFile (fileName name)
    | [] => .other

private def readPaper (text : ByteArray) : Special :=
  match (words text).filterMap fun word => length? (word.dropWhile (· == '=')).copy with
  | [width, height] => if width > 0 && height > 0 then .paper width height else .other
  | _ => .other

/-- What texts begin with, and what the rest of each says. -/
private def kinds : List (String × (ByteArray → Special)) := [
  ("ps::[begin]", (.code · true false)), ("ps::[nobreak]", (.code · true false)), ("ps::[end]", (.code · false false)), ("ps::", (.code · false false)),
  ("ps:", readCode),
  ("\"", .drawing), ("!", .header), ("header", readHeader), ("color", readColor), ("background", fun text => .background (colorOf text)), ("papersize", readPaper),
  ("landscape", fun _ => .landscape), ("em:", readEm), ("src:", fun _ => .other), ("html:", fun _ => .other)]

/-- Reads the text of a `\special`. -/
def parse (text : ByteArray) : Special :=
  let start := skipWhile isSpace text 0
  let known? := kinds.findSome? fun (word, read) =>
    if startsWith text start word then some (read (text.extract (start + word.utf8ByteSize) text.size)) else none
  match known? with
  | some known => known
  | none => (((if text.size < 1000 then tpic? (words text) else none).map Special.tpic).or (figure? text)).getD .other

/-- Whether it takes PostScript. -/
def needsPostScript : Special → Bool
  | .paper .. | .landscape | .other => false
  | _ => true

/-- The file that it names. -/
def file? : Special → Option String
  | .codeFile name | .figure name _ | .bitmap name _ | .headerFile name .. => some name
  | _ => none

/-- All that a page has. -/
def ofPage (page : Tex.Page) : Array Special :=
  page.marks.filterMap fun mark => match mark with
    | .special _ _ text => some (parse text)
    | _ => none

end Special

end Dvips

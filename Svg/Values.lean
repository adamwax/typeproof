import Pdf.Geometry
import Pdf.Encoding
import Std.Internal.Parsec.String

/-!
# Values of attributes

Numbers, lengths, colours and transformations, as SVG and style sheets write them.
-/

namespace Svg

open Pdf (Color Matrix)
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- Reads all of a text, if it is what the parser expects. There can be white space around it. -/
def read? {α : Type} (parser : Parser α) (text : String) : Option α :=
  ((ws *> parser <* ws <* eof).run text).toOption

/-- A name without the quotation marks and the white space around it. -/
def withoutMarks (name : String) : String :=
  let isMark (c : Char) : Bool := c == '"' || c == '\'' || c.isWhitespace
  ((name.dropWhile isMark).toString.dropEndWhile isMark).toString

/-! ## Numbers -/

/-- What stands between numbers. -/
def separator : Parser Unit := ws *> (skipChar ',' <|> pure ()) *> ws

/-- Whether a number is negative, as the sign in front of it says. -/
private def isNegative : Parser Bool :=
  (skipChar '-' *> pure true) <|> (skipChar '+' *> pure false) <|> pure false

/-- Adds the digits that follow to those of a number, and counts them. -/
private partial def moreDigits (value count : Nat) : Parser (Nat × Nat) := do
  match ← peek? with
  | some c => if c.isDigit then skip *> moreDigits (10 * value + (c.toNat - '0'.toNat)) (count + 1) else return (value, count)
  | none => return (value, count)

private def exponent : Parser Int := attempt do
  skipChar 'e' <|> skipChar 'E'
  let isNegative ← isNegative
  let size : Int ← digits
  return if isNegative then -size else size

def number : Parser Float := do
  let isNegative ← isNegative
  let (whole, count) ← moreDigits 0 0
  let (value, places) ← (skipChar '.' *> moreDigits whole 0) <|> pure (whole, 0)
  if count + places == 0 then fail "a number is missing"
  let exponent : Int := (← exponent <|> pure 0) - places
  let value := Float.ofScientific value (exponent < 0) (min exponent.natAbs 400)
  return if isNegative then -value else value

/-- Several numbers, with commas or spaces between them. -/
def numbers : Parser (Array Float) := many (number <* separator)

/-! ## Lengths -/

/-- A number with its unit, which can be missing. -/
structure Length where
  value : Float
  unit : String := ""
deriving Inhabited

def length : Parser Length :=
  return { value := ← number, unit := (← manyChars (satisfy fun c => c.isAlpha || c == '%')).toLower }

def lengths : Parser (Array Length) := many (length <* separator)

/-- How many of SVG's units a length has. The font's size is what `em` stands for, and `whole` what 100% does. -/
def Length.units (length : Length) (fontSize whole : Float) : Float :=
  length.value * match length.unit with
    | "pt" => 4 / 3
    | "pc" => 16
    | "in" => 96
    | "cm" => 96 / 2.54
    | "mm" => 96 / 25.4
    | "q" => 96 / 101.6
    | "em" => fontSize
    | "ex" | "ch" => fontSize / 2
    | "rem" => 16
    | "%" => whole / 100
    | _ => 1

/-- An angle in degrees. -/
def Length.degrees (length : Length) : Float :=
  length.value * match length.unit with
    | "rad" => 57.29577951308232
    | "turn" => 360
    | "grad" => 0.9
    | _ => 1

/-! ## Transformations -/

private def radians (degrees : Float) : Float := degrees / 57.29577951308232

def rotation (degrees : Float) : Matrix :=
  let sine := (radians degrees).sin
  let cosine := (radians degrees).cos
  { a := cosine, b := sine, c := -sine, d := cosine }

/-- A function such as `rotate(45)`. -/
private def call : Parser (String × Array Length) := do
  let name ← many1Chars (satisfy fun c => c.isAlphanum)
  ws *> skipChar '(' *> ws
  let arguments ← lengths
  skipChar ')'
  return (name, arguments)

private def step (fontSize : Float) (name : String) (arguments : Array Length) : Matrix :=
  let value (index : Nat) (otherwise : Float := 0) : Float := arguments[index]?.elim otherwise (·.units fontSize 0)
  let angle (index : Nat) : Float := (arguments.getD index { value := 0 }).degrees
  match name with
  | "matrix" => { a := value 0 1, b := value 1, c := value 2, d := value 3 1, e := value 4, f := value 5 }
  | "translate" => .translate (value 0) (value 1)
  | "translateX" => .translate (value 0) 0
  | "translateY" => .translate 0 (value 0)
  | "scale" => .scale (value 0 1) (value 1 (value 0 1))
  | "scaleX" => .scale (value 0 1) 1
  | "scaleY" => .scale 1 (value 0 1)
  | "rotate" => .translate (-value 1) (-value 2) * rotation (angle 0) * .translate (value 1) (value 2)
  | "skewX" => { c := (radians (angle 0)).tan }
  | "skewY" => { b := (radians (angle 0)).tan }
  | _ => {}

/-- Reads transformations, the last of which comes first. -/
def transform? (text : String) (fontSize : Float := 16) : Option Matrix :=
  (read? (many (call <* separator)) text).map (·.foldr (init := {}) fun (name, arguments) matrix =>
    matrix * step fontSize name arguments)

/-! ## Colours -/

/-- The colours that have names, each with its red, green and blue. -/
private def named : Std.HashMap String String :=
  .ofList <| pairs <| Array.toList <| Pdf.words "
    aliceblue f0f8ff antiquewhite faebd7 aqua 00ffff aquamarine 7fffd4 azure f0ffff beige f5f5dc bisque ffe4c4 black 000000
    blanchedalmond ffebcd blue 0000ff blueviolet 8a2be2 brown a52a2a burlywood deb887 cadetblue 5f9ea0 chartreuse 7fff00
    chocolate d2691e coral ff7f50 cornflowerblue 6495ed cornsilk fff8dc crimson dc143c cyan 00ffff darkblue 00008b darkcyan
    008b8b darkgoldenrod b8860b darkgray a9a9a9 darkgreen 006400 darkgrey a9a9a9 darkkhaki bdb76b darkmagenta 8b008b
    darkolivegreen 556b2f darkorange ff8c00 darkorchid 9932cc darkred 8b0000 darksalmon e9967a darkseagreen 8fbc8f
    darkslateblue 483d8b darkslategray 2f4f4f darkslategrey 2f4f4f darkturquoise 00ced1 darkviolet 9400d3 deeppink ff1493
    deepskyblue 00bfff dimgray 696969 dimgrey 696969 dodgerblue 1e90ff firebrick b22222 floralwhite fffaf0 forestgreen 228b22
    fuchsia ff00ff gainsboro dcdcdc ghostwhite f8f8ff gold ffd700 goldenrod daa520 gray 808080 green 008000 greenyellow adff2f
    grey 808080 honeydew f0fff0 hotpink ff69b4 indianred cd5c5c indigo 4b0082 ivory fffff0 khaki f0e68c lavender e6e6fa
    lavenderblush fff0f5 lawngreen 7cfc00 lemonchiffon fffacd lightblue add8e6 lightcoral f08080 lightcyan e0ffff
    lightgoldenrodyellow fafad2 lightgray d3d3d3 lightgreen 90ee90 lightgrey d3d3d3 lightpink ffb6c1 lightsalmon ffa07a
    lightseagreen 20b2aa lightskyblue 87cefa lightslategray 778899 lightslategrey 778899 lightsteelblue b0c4de lightyellow
    ffffe0 lime 00ff00 limegreen 32cd32 linen faf0e6 magenta ff00ff maroon 800000 mediumaquamarine 66cdaa mediumblue 0000cd
    mediumorchid ba55d3 mediumpurple 9370db mediumseagreen 3cb371 mediumslateblue 7b68ee mediumspringgreen 00fa9a
    mediumturquoise 48d1cc mediumvioletred c71585 midnightblue 191970 mintcream f5fffa mistyrose ffe4e1 moccasin ffe4b5
    navajowhite ffdead navy 000080 oldlace fdf5e6 olive 808000 olivedrab 6b8e23 orange ffa500 orangered ff4500 orchid da70d6
    palegoldenrod eee8aa palegreen 98fb98 paleturquoise afeeee palevioletred db7093 papayawhip ffefd5 peachpuff ffdab9 peru
    cd853f pink ffc0cb plum dda0dd powderblue b0e0e6 purple 800080 rebeccapurple 663399 red ff0000 rosybrown bc8f8f royalblue
    4169e1 saddlebrown 8b4513 salmon fa8072 sandybrown f4a460 seagreen 2e8b57 seashell fff5ee sienna a0522d silver c0c0c0
    skyblue 87ceeb slateblue 6a5acd slategray 708090 slategrey 708090 snow fffafa springgreen 00ff7f steelblue 4682b4 tan
    d2b48c teal 008080 thistle d8bfd8 tomato ff6347 turquoise 40e0d0 violet ee82ee wheat f5deb3 white ffffff whitesmoke f5f5f5
    yellow ffff00 yellowgreen 9acd32"
where
  pairs : List String → List (String × String)
    | name :: digits :: rest => (name, digits) :: pairs rest
    | _ => []

private def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Reads the digits of a colour. With three or four of them, each stands for two. -/
private def ofDigits? (digits : String) : Option Color := do
  let values ← digits.toList.mapM hexDigit?
  let values := if values.length ≤ 4 then values.flatMap fun value => [value, value] else values
  let part (high low : Nat) : Float := (16 * high + low).toFloat / 255
  match values with
  | [r, r', g, g', b, b'] => some { red := part r r', green := part g g', blue := part b b' }
  | [r, r', g, g', b, b', a, a'] => some { red := part r r', green := part g g', blue := part b b', alpha := part a a' }
  | _ => none

private def within (value : Float) : Float := max 0 (min 1 value)

/-- The colour with a hue in degrees. -/
private def ofHue (hue saturation lightness : Float) : Color :=
  let reach := saturation * min lightness (1 - lightness)
  let part (offset : Float) : Float :=
    let place := offset + hue / 30
    let place := place - 12 * (place / 12).floor
    lightness - reach * max (-1) (min (min (place - 3) (9 - place)) 1)
  { red := part 0, green := part 8, blue := part 4 }

/-- Reads the arguments of a function for colours. -/
private def ofCall? (name : String) (arguments : Array Length) : Option Color := do
  let share (index : Nat) (whole : Float) : Option Float :=
    arguments[index]?.map fun length => within (length.value / if length.unit == "%" then 100 else whole)
  let alpha := (share 3 1).getD 1
  match name with
  | "rgb" | "rgba" => return { red := ← share 0 255, green := ← share 1 255, blue := ← share 2 255, alpha }
  | "hsl" | "hsla" => return { ofHue (← arguments[0]?).degrees (← share 1 100) (← share 2 100) with alpha }
  | _ => none

/-- The first argument of a function, which can have commas inside parentheses. -/
private def firstArgument (text : String) : String :=
  go text.toList 0 ""
where
  go : List Char → Nat → String → String
    | [], _, before => before
    | c :: rest, depth, before =>
      if depth == 0 && (c == ',' || c == ')') then before
      else go rest (if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth) (before.push c)

/-- Reads a colour. Of two colours for light and dark pages, it is the first. -/
partial def color? (text : String) : Option Color :=
  let text := text.trimAscii.toString.toLower
  if let some rest := text.dropPrefix? "light-dark(" then color? (firstArgument rest.toString)
  else if let some digits := text.dropPrefix? "#" then ofDigits? digits.toString
  else if text == "transparent" then some { alpha := 0 }
  else if let some digits := named[text]? then ofDigits? digits
  else do
    /- New style sheets have a slash before the opacity. -/
    let (name, arguments) ← read? call (text.replace "/" " ")
    ofCall? name arguments

end Svg

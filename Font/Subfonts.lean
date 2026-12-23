import Pdf.Encoding
import Font.PostScript
import Std.Data.HashMap

/-!
Subfont definition files such as `Unicode.sfd`. A font of TeX has 256 characters at most, so TeX takes a larger one for many
fonts, and these files say which characters each of them has.
-/

namespace Font

open PostScript (natural?)

/-- The parts of a large font. Each has a name, and a character for every code, or 0 where there is none. -/
abbrev Subfonts := Std.HashMap String (Array Nat)

namespace Subfonts

/-- Reads a number, which is hexadecimal after `0x` and octal after `0`. -/
def number? (text : String) : Option Nat :=
  match text.dropPrefix? "0x" with
  | some digits => natural? 16 digits.toString
  | none => natural? (if text.startsWith "0" then 8 else 10) text

/-- Reads the characters of a part. The first is for code 0, unless a code with a colon comes before it. A range has `_`
between its first and its last character. -/
def characters (words : List String) : Array Nat := Id.run do
  let mut found := .replicate 256 0
  let mut code := 0
  for word in words do
    match word.dropSuffix? ":", (word.splitOn "_").mapM number? with
    | some start, _ => code := (number? start.toString).getD code
    | none, some (first :: others) =>
      for character in [first:others.getLastD first + 1] do
        found := found.setIfInBounds code character
        code := code + 1
    | none, _ => pure ()
  return found

/-- Reads a file. Every line has a part, and goes on in the next one if it ends in a backslash. -/
def parse (file : ByteArray) : Subfonts :=
  (((Pdf.Syntax.latin1 file).replace "\\\n" " ").splitOn "\n").foldl (init := {}) fun parts line =>
    match (Pdf.words line).toList with
    | [] => parts
    | name :: words => if name.startsWith "#" then parts else parts.insert name (characters words)

/-- The names of the glyphs for the characters of a part. -/
def encoding (characters : Array Nat) : Pdf.Encoding :=
  characters.map fun character =>
    let digits := (String.ofList (Nat.toDigits 16 character)).toUpper
    if character == 0 then "" else "uni".pushn '0' (4 - digits.length) ++ digits

end Subfonts

end Font

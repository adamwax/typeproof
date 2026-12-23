import Font.Subfonts
import Std.Data.HashSet

/-! Font maps such as `pdftex.map`, which say what outlines the fonts of TeX have. -/

namespace Font

open PostScript
open Pdf (Decimal)
open Pdf.Syntax (isSpace latin1 skipWhile)

/-- What a line of a font map says about a TeX font. -/
structure MapEntry where
  /-- The name of the font's TFM file, without extension. -/
  name : String
  /-- The name that the outlines go by. -/
  postScriptName : Option String := none
  /-- The `Flags` for the PDF's font descriptor. -/
  flags : Option Nat := none
  /-- How many units the outlines lean to the right for each unit upwards. -/
  slant : Decimal := 0
  /-- How many times as wide as usual the outlines are. -/
  extend : Decimal := 1
  encodingFile : Option String := none
  /-- The character that each code stands for, if the font is a part of a larger one. -/
  characters : Option (Array Nat) := none
  fontFile : Option String := none
  /-- Whether the PDF should have all glyphs of the font, not only those it uses. -/
  isComplete : Bool := false
deriving Repr, BEq, Inhabited

namespace MapEntry

private inductive Word where
  | plain (text : String)
  /-- What stands between double quotes. -/
  | special (text : String)
  /-- A file name, and what stands before it after the first `<`. -/
  | file (mark name : String)

private partial def splitWords (line : List Char) : List Word :=
  match line.dropWhile Char.isWhitespace with
  | [] => []
  | '"' :: rest =>
    let (text, rest) := rest.span (· != '"')
    .special (.ofList text) :: splitWords (rest.drop 1)
  | '<' :: rest =>
    let (mark, rest) := rest.span fun char => char == '<' || char == '['
    let (name, rest) := (rest.dropWhile Char.isWhitespace).span (!·.isWhitespace)
    .file (.ofList mark) (.ofList name) :: splitWords rest
  | rest =>
    let (text, rest) := rest.span (!·.isWhitespace)
    .plain (.ofList text) :: splitWords rest

/-- Applies PostScript instructions such as `.167 SlantFont`. Those that change the encoding have no
effect, since a font map repeats them as the name of a file. -/
private def applySpecial (entry : MapEntry) (text : String) : Except String MapEntry := do
  let mut entry := entry
  let mut operand := none
  for word in Pdf.words text do
    if word == "SlantFont" || word == "ExtendFont" then
      let some value := operand | throw s!"{entry.name} has {word} without a number"
      let limit := if word == "SlantFont" then 1 else 2
      if value.toFloat.abs > limit then
        throw s!"{entry.name} has {word} with {showNumber value}, which is more than {limit}"
      entry := if word == "SlantFont" then { entry with slant := value } else { entry with extend := value }
    operand := number? word
  return entry

/-- Reads a line of a font map. A font file without `<` before its name is not for embedding, so it is
left out. -/
def parse (line : String) : Except String MapEntry := do
  let .plain name :: rest := splitWords line.toList | throw s!"a font map line has no name: {line}"
  let (postScriptName, rest) := match rest with
    | .plain word :: others => if (natural? 10 word).isSome then (none, rest) else (some word, others)
    | _ => (none, rest)
  let flags := match rest with
    | .plain word :: _ => natural? 10 word
    | _ => none
  let mut entry : MapEntry := { name, postScriptName, flags }
  for word in rest do
    match word with
    | .plain _ => pure ()
    | .special text => entry ← entry.applySpecial text
    | .file mark file =>
      entry :=
        if mark.endsWith "[" || file.toLower.endsWith ".enc" then { entry with encodingFile := some file }
        else { entry with fontFile := some file, isComplete := mark == "<" }
  return entry

/-- What an entry says about each of some `fonts` that it is for. One with a name such as `unisong@Unicode@` is for all parts
of a larger font: the file `Unicode.sfd` has the names of the parts, and those stand between `unisong` and what comes last. -/
def split (entry : MapEntry) (fonts : Std.HashSet ByteArray) (subfonts? : String → IO (Option Subfonts)) :
    ExceptT String IO (Array MapEntry) := do
  let [first, definition, last] := entry.name.splitOn "@" | return #[entry]
  let candidates := fonts.toArray.filterMap fun font => do
    let name ← String.fromUTF8? font
    let part ← (← name.dropPrefix? first).dropSuffix? last
    return (name, part.toString)
  if candidates.isEmpty then return #[]
  let some parts ← subfonts? s!"{definition}.sfd" | throw s!"there is no file {definition}.sfd, which {entry.name} needs"
  return candidates.filterMap fun (name, part) => parts[part]?.map fun characters => { entry with name, characters }

end MapEntry

/-- The entries of font maps, by the names of their TFM files. -/
abbrev FontMap := Std.HashMap String MapEntry

namespace FontMap

/-- What to do with an entry for a font that may have one already. -/
inductive Mode where
  | addMissing
  | replace
  | remove
deriving Repr, BEq, Inhabited

/-- Reads what a font map says about some `fonts` into `map`. Such a map can have more than 40 000 lines, so those about
other fonts are passed over, and the rest too once every font has the entry that `addMissing` would give it. The answer
also has a complaint for each line it reads that makes no sense. -/
def read (map : FontMap) (mode : Mode) (fonts : Std.HashSet ByteArray) (subfonts? : String → IO (Option Subfonts))
    (text : ByteArray) : IO (FontMap × Array String) := do
  let mut map := map
  let mut complaints := #[]
  let mut start := skipWhile isSpace text 0
  while start < text.size && !(mode == .addMissing && map.size == fonts.size) do
    let stop := skipWhile (· != '\n'.toUInt8) text start
    let name := text.extract start (skipWhile (!isSpace ·) text start)
    let isNameless := text[start]! == '<'.toUInt8 || text[start]! == '"'.toUInt8
    let isSplit := skipWhile (· != '@'.toUInt8) name 0 < name.size
    if isNameless || isSplit || fonts.contains name then
      let line := text.extract start stop
      let entries : ExceptT String IO (Array MapEntry) := do
        (← MapEntry.parse ((String.fromUTF8? line).getD (latin1 line))).split fonts subfonts?
      match ← entries.run with
      | .error complaint => complaints := complaints.push complaint
      | .ok entries =>
        for entry in entries do
          map := match mode with
            | .addMissing => map.insertIfNew entry.name entry
            | .replace => map.insert entry.name entry
            | .remove => map.erase entry.name
    start := skipWhile isSpace text stop
  return (map, complaints)

end FontMap

end Font

import Pygments.Encoding
import Pygments.Highlight
import Pygments.Minted.Code
import Tex.Files
import Tex.PdfTeX.Md5

/-! # Listings: from what `minted` asks for to their LaTeX -/

namespace Pygments.Minted

open Tex (FileAccess)

/-! ## Options -/

/-- What an option can be. -/
private inductive Kind where
  | switch | count | position | case

namespace Kind

private def description : Kind → String
  | switch => "\"true\" or \"false\""
  | count => "non-negative integer or \"none\""
  | position => "positive integer"
  | case => "\"none\", \"lower\", \"upper\", \"capitalize\""

private def accepts (kind : Kind) (value : String) : Bool :=
  let isPositive := !value.isEmpty && !value.startsWith "0" && value.all Char.isDigit
  match kind with
  | switch => ["true", "false"].contains value
  | count => isPositive || ["0", "none"].contains value
  | position => isPositive
  | case => ["none", "lower", "upper", "capitalize"].contains value

end Kind

/-- The options that cannot be just anything. -/
private def kinds : List (String × Kind) := [
  ("autogobble", .switch), ("funcnamehighlighting", .switch), ("gobble", .count), ("gobblefilter", .count),
  ("keywordcase", .case), ("mathescape", .switch), ("python3", .switch), ("rangeregexdotall", .switch),
  ("rangeregexmatchnumber", .position), ("rangeregexmultiline", .switch), ("startinline", .switch), ("stripall", .switch),
  ("stripnl", .switch), ("texcl", .switch), ("texcomments", .switch), ("tokenmerge", .switch)]

/-- A text for an error message, as it is and between quotation marks. -/
def quoted (text : String) : String := s!"\\detokenize\{\"{text}\"}"

/-- What is wrong with the options of a listing. -/
def wrongOptions (request : Request) : List String :=
  kinds.filterMap fun (name, kind) => do
    let value ← request.lookup s!"pyopt.{name}"
    guard !kind.accepts value
    return s!"Key \"{name}\" has invalid value {quoted value} (expected {kind.description})"

private def trim (text : String) : String :=
  ((text.dropWhile CharSet.space.contains).dropEndWhile CharSet.space.contains).copy

/-- The words in a value. If there are commas, only these are between them. -/
private def words (value : String) (gap : Char → Bool) : List String :=
  let parts := if value.contains ',' then value.splitOn "," else (value.split gap).toList.map (·.copy)
  (parts.map trim).filter (!·.isEmpty)

/-- The options with names that count as keywords. If a name is in several of them, the first one counts. -/
private def keywordOptions : List (String × TokenType) := [
  ("extrakeywordstype", "Keyword.Type"), ("extrakeywordsreserved", "Keyword.Reserved"),
  ("extrakeywordspseudo", "Keyword.Pseudo"), ("extrakeywordsnamespace", "Keyword.Namespace"),
  ("extrakeywordsdeclaration", "Keyword.Declaration"), ("extrakeywordsconstant", "Keyword.Constant"),
  ("extrakeywords", "Keyword")]

private def filters (request : Request) : List Filter :=
  let merge := if request.isOn "tokenmerge" then [Filter.merge] else []
  let case := match request.option "keywordcase" with
    | "lower" => [Filter.keywordCase .lower]
    | "upper" => [Filter.keywordCase .upper]
    | "capitalize" => [Filter.keywordCase .capitalized]
    | _ => []
  let tags := words (request.option "codetagify") CharSet.space.contains
  let count := request.number "gobblefilter"
  merge ++ case ++ (if tags.isEmpty then [] else [Filter.codeTags tags]) ++ (if count == 0 then [] else [Filter.gobble count])

private def format (request : Request) : Format where
  commandPrefix := request.option "commandprefix"
  environment := request.option "literalenvname"
  texComments := request.isOn "texcomments"
  mathEscape := request.isOn "mathescape"
  escapeInside? := match (request.option "escapeinside").toList with
    | [left, right] => some (left, right)
    | _ => none

private def highlighter (request : Request) : Except String Highlighter := do
  let language := request.option "lexer"
  let problem := if language.contains ".py" then "is a program in Python, which cannot run here" else "is unknown"
  let some name := lexerName? language | throw s!"Pygments lexer {quoted language} {problem}"
  let options := ["python3", "funcnamehighlighting", "startinline"].map fun option => (option, request.option option)
  return {
    lexer := { name, options, states := ["root"] }
    keywords := keywordOptions.flatMap fun (option, type) => (words (request.option option) (· == ' ')).map (·, type)
    margin := if request.isOn "stripall" then .blanks else if request.isOn "stripnl" then .lineEnds else .nothing
    filters := filters request
    format := format request }

/-! ## Files -/

/-- A checksum as pdfTeX writes it. -/
private def hexadecimal (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun text byte =>
    let digit (value : UInt8) := (Nat.digitChar value.toNat).toUpper
    (text.push (digit (byte >>> 4))).push (digit (byte &&& 15))

/-- The code of a listing, which can be in a file. If the document soon writes another listing to the same file, as with
`tcolorbox`, the request has the code as well. -/
private def readCode (files : FileAccess) (request : Request) : ExceptT String (StateT Shared IO) String := do
  if let some code := request.lookup "code" then return code
  let name := request.get "inputfilepath"
  let some bytes ← files.read name | throw s!"Cannot locate file {quoted name}"
  unless hexadecimal (Tex.PdfTex.md5 bytes) == (request.get "inputfilemdfivesum").toUpper do
    throw s!"Cannot find the correct input file {quoted name}; there may be multiple files with the same name, or the file \
      may have been modified during compilation, or if this is a temporary file it may need \
      \\detokenize\{highlightmode=immediate} (or instead need its file extension registered with \
      \\string\\MintedRegisterTempFileExtension)"
  let encoding := request.option "encoding"
  let some { decode, .. } := encoding? encoding
    | throw s!"Cannot decode file {quoted name}, because encoding={quoted encoding} is unknown"
  let some code := decode bytes | throw s!"Cannot decode file {quoted name} with encoding={quoted encoding}"
  return code

/-- Makes the LaTeX for a listing. -/
def highlight (files : FileAccess) (request : Request) : ExceptT String (StateT Shared IO) String := do
  let highlighter ← highlighter request
  let code ← shownCode request (← readCode files request)
  modifyGet fun shared => (highlighter.run code).run { shared with fuel := fuelFor code }

end Pygments.Minted

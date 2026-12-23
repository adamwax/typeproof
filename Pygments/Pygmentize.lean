import Pygments.Encoding
import Pygments.Highlight
import Pygments.Minted.Code
import Pygments.Style
import Tex.Files

/-!
# The programs of older packages

`minted` before version 3 runs `pygmentize` for every listing, and Python to take away what its lines are indented with. So do
a few other packages. Each command says all there is to know in its arguments.
-/

namespace Pygments

open Tex (FileAccess)

/-- Whether a file is a package that runs `pygmentize`. The third version of `minted` does not. -/
def runsPygmentize (name : String) (content : ByteArray) : Bool :=
  let name := (name.splitOn "/").getLastD name
  ["minted.sty", "minted1.sty", "minted2.sty", "texments.sty", "verbments.sty"].contains name
    && (String.fromUTF8Lossy content).contains "pygmentize"

/-! ## Arguments -/

/-- What the arguments of `pygmentize` say. -/
private structure Arguments where
  language? : Option String := none
  style? : Option String := none
  /-- The last one with a name counts, so it comes first. -/
  options : Options := []
  filters : Array (String × Options) := #[]
  input? : Option String := none
  output : String := Tex.standardOutput

/-- Reads an option with its value. One without a value is on. -/
private def readOption (text : String) : String × String :=
  match text.splitOn "=" with
  | [name] => (name, "True")
  | name :: value => (name, "=".intercalate value)
  | [] => (text, "True")

private def readOptions (text : String) : Options :=
  (text.splitOn ",").reverse.map fun part =>
    let (name, value) := readOption part.trimAscii.copy
    (name.trimAscii.copy, value.trimAscii.copy)

private def Arguments.read (arguments : Arguments) : List String → Except String Arguments
  | [] => return arguments
  | "-l" :: language :: rest => { arguments with language? := some language }.read rest
  | "-S" :: style :: rest => { arguments with style? := some style }.read rest
  | "-o" :: output :: rest => { arguments with output }.read rest
  | "-O" :: options :: rest => { arguments with options := readOptions options ++ arguments.options }.read rest
  | "-P" :: option :: rest => { arguments with options := readOption option :: arguments.options }.read rest
  | "-F" :: filter :: rest =>
    let (name, options) := match filter.splitOn ":" with
      | name :: options@(_ :: _) => (name, readOptions (":".intercalate options))
      | _ => (filter, [])
    { arguments with filters := arguments.filters.push (name, options) }.read rest
  | "-f" :: formatter :: rest => do
    unless ["latex", "tex"].contains formatter do throw s!"it only writes LaTeX, not {formatter}"
    arguments.read rest
  | argument :: rest => do
    if argument.startsWith "-" then throw s!"it does not know the option {argument}"
    { arguments with input? := some argument }.read rest

/-! ## Listings -/

private def readFilter (name : String) (options : Options) : Except String Filter := do
  match name with
  | "tokenmerge" => return .merge
  | "gobble" =>
    let number := (options.lookup "n").getD "0"
    let some number := number.toNat? | throw s!"it cannot take away {number} characters"
    return .gobble number
  | "codetagify" =>
    let tags := (options.lookup "codetags").getD "XXX TODO FIXME BUG NOTE"
    return .codeTags ((tags.split Char.isWhitespace).toList.map (·.copy) |>.filter (!·.isEmpty))
  | "keywordcase" =>
    match (options.lookup "case").getD "lower" with
    | "lower" => return .keywordCase .lower
    | "upper" => return .keywordCase .upper
    | "capitalize" => return .keywordCase .capitalized
    | case => throw s!"there is no case {case}"
  | _ => throw s!"it does not know the filter {name}"

private def readFormat (options : Options) : Format where
  commandPrefix := (options.lookup "commandprefix").getD "PY"
  environment := (options.lookup "envname").getD "Verbatim"
  numbers? := if options.isSet "linenos" then
    let number (name : String) := ((options.lookup name).bind (·.toNat?)).getD 1
    some (number "linenostart", number "linenostep") else none
  texComments := options.isSet "texcomments"
  mathEscape := options.isSet "mathescape"
  escapeInside? := match (options.lookup "escapeinside").map (·.toList) with
    | some [left, right] => some (left, right)
    | _ => none
  options := (options.lookup "verboptions").getD ""

private def Arguments.highlighter (arguments : Arguments) : Except String Highlighter := do
  let { language?, options, filters, .. } := arguments
  let some language := language?.filter (!·.isEmpty) | throw "it needs the name of a language"
  let some name := lexerName? language | throw s!"it does not know the language {language}"
  return {
    lexer := { name, options, states := ["root"] }
    margin := if options.isSet "stripall" then .blanks else if options.isSet "stripnl" true then .lineEnds else .nothing
    filters := (← filters.mapM fun (name, options) => readFilter name options).toList
    format := readFormat options }

/-- Writes the listing that the arguments ask for. -/
private def Arguments.writeListing (arguments : Arguments) (files : FileAccess) : ExceptT String IO Unit := do
  let highlighter ← arguments.highlighter
  let some input := arguments.input? | throw "it needs a file"
  let some bytes ← files.read input | throw s!"there is no file {input}"
  let name := (arguments.options.lookup "encoding").getD (if bytes.validateUTF8 then "utf-8" else "latin-1")
  let some encoding := encoding? name | throw s!"it does not know the encoding {name}"
  let some code := encoding.decode bytes | throw s!"{input} is not in the encoding {name}"
  let (listing, _) := (highlighter.run code).run { fuel := fuelFor code }
  let output? := (arguments.options.lookup "outencoding").elim (some encoding) encoding?
  let some bytes := output?.bind (·.encode listing) | throw s!"{input} cannot be written in the encoding of the output"
  files.write arguments.output bytes

/-- Does what the arguments ask for. -/
private def Arguments.carryOut (arguments : Arguments) (files : FileAccess) : ExceptT String IO Unit := do
  let some style := arguments.style? | arguments.writeListing files
  let some commands := styleCommands? style (readFormat arguments.options).commandPrefix | throw s!"there is no style {style}"
  files.write arguments.output s!"\n{commands}\n".toUTF8

/-- The program `pygmentize`, as far as packages for LaTeX need it. -/
def pygmentize : Tex.Program := fun files arguments => do
  match ← (do (← ({} : Arguments).read arguments).carryOut files : ExceptT String IO Unit) with
  | .ok () => return none
  | .error problem => return some s!"leantex Warning: pygmentize has not worked, because {problem}."

/-! ## Indents -/

/-- What packages have Python do. For the option `autogobble`, version 2 of `minted` runs a small program that takes away what
all lines of a listing start with. The texts in it are the names of files and how to open them, but the first name can also be
an argument. Only some of the lines belong to the listing, and those before and after them are treated on their own. In version
2.6, the lines after the listing count as a part of it. -/
def python : Tex.Program := fun files arguments => do
  let "-c" :: program :: more := arguments | return some "leantex Warning: programs in Python cannot run here."
  let texts := (program.splitOn "\"").zipIdx.filterMap fun (text, index) => if index % 2 == 1 then some text else none
  let input :: "r" :: encoding :: output :: _ := (if program.contains "sys.argv[1]" then more.take 1 else []) ++ texts
    | return some "leantex Warning: programs in Python cannot run here."
  let number (name : String) : Nat :=
    ((program.splitOn s!"{name} = ")[1]?.bind fun rest => (rest.takeWhile Char.isDigit).toNat?).getD 0
  let some bytes ← files.read input | files.remove output; return some s!"leantex Warning: there is no file {input}."
  let some { decode, encode } := encoding? encoding | return some s!"leantex Warning: the encoding {encoding} is unknown."
  let some code := decode bytes | return some s!"leantex Warning: {input} is not in the encoding {encoding}."
  let lines := linesOf ((code.replace "\r\n" "\n").replace "\r" "\n")
  let start := number "fvstartnum" - 1
  let stop := if number "fvstopnum" == 0 || program.contains "min(s" then lines.length else max start (number "fvstopnum")
  let parts := [lines.take start, (lines.take stop).drop start, lines.drop stop]
  let some bytes := encode (String.join (parts.map fun lines => Minted.dedent (String.join lines))) | return none
  files.write output bytes
  return none

end Pygments

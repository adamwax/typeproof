import Pygments.Token

/-!
# Tokens in LaTeX

A token becomes `\PYG{k+kt}{int}`: a command, the short names of its type and of the more general ones, and its text.
-/

namespace Pygments

/-- What LaTeX is given besides the tokens. -/
structure Format where
  /-- How the commands start. -/
  commandPrefix : String := "PY"
  environment : String := "Verbatim"
  /-- The number of the first line, and how many lines there are from one number to the next, if there are numbers. -/
  numbers? : Option (Nat × Nat) := none
  /-- Whether comments are LaTeX. -/
  texComments : Bool := false
  /-- Whether formulas in comments are LaTeX. -/
  mathEscape : Bool := false
  /-- What is between these characters is LaTeX, except in strings. -/
  escapeInside? : Option (Char × Char) := none
  /-- More options for the environment. -/
  options : String := ""

/-! ## Names of types -/

private def shortNames : Thunk (Std.HashMap String String) := .mk fun _ =>
  ((include_str "Tables/types.txt").splitOn "\n").foldl (init := ∅) fun names line =>
    match line.splitOn " " with
    | [type, short] => names.insert type short
    | _ => names

/-- The short name of a type, which comes first, with those that it is a special case of. One that is not in the table is
called like the next one and its own name. -/
private def shortName : List TokenType → String
  | [] => ""
  | type :: general =>
    shortNames.get[type.name]?.getD (shortName general ++ (type.name.splitOn ".").getLastD "")

/-- The names of a type for the command, from the most general one on. -/
private def commandNames (type : TokenType) : String :=
  let (names, _) := type.ancestors.foldl (init := (#[], [])) fun (names, general) type =>
    (names.push (shortName (type :: general)), type :: general)
  "+".intercalate names.toList

/-! ## Texts -/

/-- The characters that mean something in LaTeX, and what their commands are called. -/
def specialCharacters : List (Char × String) := [
  ('\\', "bs"), ('_', "us"), ('{', "ob"), ('}', "cb"), ('^', "ca"), ('&', "am"), ('<', "lt"), ('>', "gt"), ('#', "sh"),
  ('%', "pc"), ('$', "dl"), ('-', "hy"), ('\'', "sq"), ('"', "dq"), ('~', "ti")]

/-- Pygments takes these control characters for three of the others. -/
private def controlCharacters : List (Char × String) := [('\x00', "bs"), ('\x01', "ob"), ('\x02', "cb")]

namespace Format

private def addEscaped (format : Format) (done : String) (c : Char) : String :=
  match (specialCharacters ++ controlCharacters).lookup c with
  | some name => done ++ "\\" ++ format.commandPrefix ++ "Z" ++ name ++ "{}"
  | none => done.push c

/-- The text with a command for each character that means something in LaTeX. -/
def escape (format : Format) (text : String) : String := text.foldl format.addEscaped ""

/-- Escapes what is not between two characters. Without the second one, the first one means nothing. -/
private def escapeAround (format : Format) (left right : Char) (text : String) : String :=
  let (done, inside?) := text.foldl (init := ("", none)) fun (done, inside?) c =>
    match inside? with
    | some inside => if c == right then (done ++ inside, none) else (done, some (inside.push c))
    | none => if c == left then (done, some "") else (format.addEscaped done c, none)
  inside?.elim done fun inside => done ++ format.escape (left.toString ++ inside)

/-- Escapes what is not between dollars. -/
private def escapeAroundMath (format : Format) (text : String) : String :=
  let (done, _) := text.foldl (init := ("", false)) fun (done, isMath) c =>
    if c == '$' then (done.push c, !isMath) else (if isMath then done.push c else format.addEscaped done c, isMath)
  done

/-- Escapes what the comment starts with, which is the same character again and again. -/
private def escapeMark (format : Format) (text : String) : String :=
  let mark := text.takeWhile fun (c : Char) => some c == text.front?
  format.escape mark.copy ++ text.drop mark.copy.length

private def escapeComment (format : Format) (text : String) : String :=
  if format.texComments then format.escapeMark text
  else if format.mathEscape then format.escapeAroundMath text
  else match format.escapeInside? with
    | some (left, right) => format.escapeAround left right text
    | none => format.escape text

/-! ## The environment -/

/-- Adds a text with a command around each of its lines. -/
private def addLines (format : Format) (done names text : String) : String :=
  if names.isEmpty then done ++ text else
  let add (done line : String) :=
    if line.isEmpty then done else done ++ "\\" ++ format.commandPrefix ++ "{" ++ names ++ "}{" ++ line ++ "}"
  match text.splitOn "\n" with
  | [] => done
  | line :: lines => lines.foldl (fun done line => add (done.push '\n') line) (add done line)

private def body (format : Format) (tokens : Array Token) : String :=
  let (done, _) := tokens.foldl (init := ("", (∅ : Std.HashMap TokenType String))) fun (done, known) { type, text, .. } =>
    let names := known[type]?.getD (commandNames type)
    let text :=
      if type.isIn "Comment" then format.escapeComment text
      else if type.isIn "Escape" then text
      else format.escape text
    (format.addLines done names text, known.insertIfNew type names)
  done

/-- The environment with the code. -/
def write (format : Format) (tokens : Array Token) : String :=
  let hasMath := format.mathEscape || format.texComments || format.escapeInside?.isSome
  let codes := if hasMath then ",codes={\\catcode`\\$=3\\catcode`\\^=7\\catcode`\\_=8\\relax}" else ""
  let { environment, numbers?, options, .. } := format
  let numbers := numbers?.elim "" fun (first, step) => s!",numbers=left,firstnumber={first},stepnumber={step}"
  let options := s!"{numbers}{codes}{if options.isEmpty then "" else s!",{options}"}"
  s!"\\begin\{{environment}}[commandchars=\\\\\\\{\\}{options}]\n{format.body tokens}\\end\{{environment}}\n"

end Format

end Pygments

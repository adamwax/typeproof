import Pygments.Lexer

/-!
# Sessions: what somebody has typed, and what came back

What has been typed is code in some language, with a prompt in front of each line. The lexer for that language gets all lines
that follow each other at once, without their prompts.
-/

namespace Pygments

/-- What a line of a session is. -/
private inductive Line where
  /-- Code that goes on from line to line. In front of it are things like a prompt. -/
  | code (front : List (TokenType × String)) (code : String)
  | output (parts : List (TokenType × String))
  /-- Something for a lexer of its own. -/
  | other (lexer text : String)

/-- A kind of session. `σ` is what there is to remember from one line to the next. -/
private structure Session (σ : Type) where
  /-- The lexer for the code. -/
  lexer : String
  options : Options := []
  start : σ
  /-- Says what a line is. It also gets the code in front of the line that is not finished yet. -/
  read : (memory : σ) → (code line : String) → LexerM (Line × σ)

private def Session.run {σ : Type} (session : Session σ) : Lexer := fun options _ text => do
  let options := session.options ++ options
  let mut tokens := #[]
  let mut code := ""
  let mut fronts := #[]
  let mut memory := session.start
  let finish (code : String) (fronts : Array (Nat × Array Token)) : LexerM (Array Token) := do
    if fronts.isEmpty then return #[]
    return insertInto (← runLexer { name := session.lexer, options, states := ["root"] } code) fronts
  for line in linesOf text do
    let (line, next) ← session.read memory code line
    memory := next
    if let .code front more := line then
      fronts := fronts.push (code.utf8ByteSize, tokensOf front)
      code := code ++ more
      continue
    tokens := tokens ++ (← finish code fronts)
    code := ""
    fronts := #[]
    match line with
    | .output parts => tokens := tokens ++ tokensOf parts
    | .other lexer text => tokens := tokens ++ (← runLexer { name := lexer, options, states := ["root"] } text)
    | .code .. => pure ()
  tokens := tokens ++ (← finish code fronts)
  return tokensOf (tokens.toList.map fun { type, text, .. } => (type, text))

private def output (line : String) (type : TokenType := "Generic.Output") : Line := .output [(type, line)]

/-- A line of code with so many bytes in front of it. -/
private def prompted (line : String) (length : Nat) (type : TokenType := "Generic.Prompt") : Line :=
  .code [(type, textBetween line 0 length)] (textBetween line length line.utf8ByteSize)

/-! ## Shells -/

/-- A session with a shell. The first group of `prompt` is a prompt, and the second one the code. After a backslash at the end
of a line, the next line goes on, and can have the prompt `more`. If `goesOn`, this prompt is enough for that. -/
private def shell (lexer prompt more : String) (goesOn : Bool := false) : Lexer :=
  let environment := pattern r"(\([^)]*\))(\s*)"
  let prompt := pattern prompt
  Session.run {
    lexer
    start := ()
    read := fun () code line => do
      -- The name of an environment of Python can be in front of everything.
      let environment? ← matchAt? environment line
      let (nameEnd, start) := environment?.elim (0, 0) fun { stop, groups, .. } => ((groups.get? 1).elim 0 (·.2), stop)
      let rest := textBetween line start line.utf8ByteSize
      let parts (type : TokenType) (length : Nat) : List (TokenType × String) := [
        ("Generic.Prompt.VirtualEnv", textBetween line 0 nameEnd), ("Text", textBetween line nameEnd start),
        (type, textBetween rest 0 length)]
      let add (length : Nat) : Line :=
        .code (parts "Generic.Prompt" length) (textBetween rest length rest.utf8ByteSize)
      if let some { groups, .. } ← matchAt? prompt rest then return (add ((groups.get? 1).elim 0 (·.2)), ())
      let continues := code.endsWith "\\\n"
      if (continues || goesOn) && rest.startsWith more then return (add more.utf8ByteSize, ())
      return (if continues then add 0 else .output (parts "Generic.Output" rest.utf8ByteSize), ()) }

def bashSession : Lexer :=
  shell "BashLexer" (more := "> ") <| r"((?:(?:\[.*?\])|(?:\(\S+\))?(?:| |sh\S*?|\w+\S+[@:]\S+(?:\s+\S+)?|\[\S+[@:][^\n]+\].+))"
    ++ r"\s*[$#%]\s*)(.*\n?)"

def tcshSession : Lexer := shell "TcshLexer" r"([^>]+>)(.*\n?)" "? "

def dosSession : Lexer := shell "BatchLexer" r"([^>]*>)(.*\n?)" "More? "

def powerShellSession : Lexer := shell "PowerShellLexer" r"((?:\[[^]]+\]: )?PS[^>]*> ?)(.*\n?)" "> " (goesOn := true)

/-! ## Languages with a prompt for every line -/

/-- A session in which every line of code has a prompt. `outputType` says what the other lines are. -/
private def simple (lexer prompt : String) (options : Options := []) (outputType : String → TokenType := fun _ => "Generic.Output") :
    Lexer :=
  let prompt := pattern prompt
  Session.run {
    lexer, options
    start := ()
    read := fun () _ line => do
      match ← matchAt? prompt line with
      | some { stop, .. } => return (prompted line stop, ())
      | none => return (output line (outputType line), ()) }

def dylanSession : Lexer := simple "DylanLexer" r"\?| "

def erlangSession : Lexer :=
  simple "ErlangLexer" r"(?:\([\w@_.]+\))?\d+>(?=\s|\Z)" (outputType := fun line =>
    if line.startsWith "*" then "Generic.Traceback" else "Generic.Output")

def phpSession : Lexer := simple "PhpLexer" r">>> |\.\.\. |\.\.\.(?=\s*\Z)" [("startinline", "true")]

/-- A session with Python. An option says whether it is Python 3 or 2. -/
def pythonSession : Lexer := fun options _ text => do
  let version := if options.isSet "python3" true then "" else "2"
  let run (name : String) : Call := { name, options, states := ["root"] }
  let tokens ← fill (← runLexer (run "_PythonConsoleLexerBase") text) "Other.Code" (run s!"Python{version}Lexer")
  fill tokens "Other.Traceback" (run s!"Python{version}TracebackLexer")

def rSession : Lexer := simple "SLexer" r"[>+][\s\S]"

def rubySession : Lexer :=
  simple "RubyLexer" <| r#"irb\([a-zA-Z_]\w*\):\d{3}:\d+[>*"'] |>> |\?> "#

def sqliteSession : Lexer :=
  let prompt := pattern "(?:sqlite|   ...)>(?= )"
  Session.run {
    lexer := "SqlLexer"
    start := ()
    read := fun () _ line => do
      match ← matchAt? prompt line with
      | some { stop, .. } =>
        let code := textBetween line (stop + 1) line.utf8ByteSize
        return (.code [("Generic.Prompt", textBetween line 0 stop), ("Text.Whitespace", " ")] code, ())
      | none => return (output line (if line.startsWith "SQL error: " then "Generic.Traceback" else "Generic.Output"), ()) }

def nodeSession : Lexer :=
  Session.run {
    lexer := "JavascriptLexer"
    start := ()
    read := fun () _ line => do
      if line.startsWith "> " then
        return (.code [("Generic.Prompt", ">"), ("Text.Whitespace", " ")] (line.drop 2).copy, ())
      if line.startsWith "..." then return (prompted line (line.takeWhile '.').utf8ByteSize, ())
      return (.other "JavascriptLexer" line, ()) }

/-! ## Languages in which lines depend on those before -/

def elixirSession : Lexer :=
  let prompt := pattern r"(iex|\.{3})((?:\([\w@_.]+\))?\d+|\(\d+\))?> "
  Session.run {
    lexer := "ElixirLexer"
    start := false
    read := fun isError _ line => do
      if line.startsWith "** " then return (prompted line (line.dropSuffix "\n").utf8ByteSize "Generic.Error", true)
      if let some { stop, .. } ← matchAt? prompt line then return (prompted line stop, false)
      return (output line (if isError then "Generic.Error" else "Generic.Output"), isError) }

/-- Whether the lines before are code, output, or an error. -/
private inductive Before where
  | code | output | error
deriving BEq

/-- A line that is no code. An error goes on until there is code again. -/
private def result (before : Before) (line error : String) : Line × Before :=
  if before == .error || line.startsWith error then (output line "Generic.Error", .error) else (output line, .output)

def gapSession : Lexer :=
  Session.run {
    lexer := "GAPLexer"
    start := Before.code
    read := fun before _ line => do
      if line.startsWith "gap> " || line.startsWith "brk> " then return (prompted line 5, .code)
      if before == .code && line.startsWith "> " then return (prompted line 2, .code)
      return result before line "Error, " }

def juliaSession : Lexer :=
  Session.run {
    lexer := "JuliaLexer"
    start := Before.code
    read := fun before _ line => do
      if line.startsWith "julia>" then return (prompted line 6, .code)
      if line.startsWith "help?>" || line.startsWith "shell>" then
        return (.output [("Generic.Prompt", (line.take 6).copy), ("Text", (line.drop 6).copy)], .code)
      if before == .code && line.startsWith "      " then return (prompted line 6 "Text.Whitespace", .code)
      return result before line "ERROR: " }

def matlabSession : Lexer :=
  Session.run {
    lexer := "MatlabLexer"
    start := false
    read := fun continues code line => do
      let next := line.trimAscii.endsWith "..."
      if line.startsWith ">>" then return (prompted line (if line.startsWith ">> " then 3 else 2), next)
      if line.startsWith "???" then return (.code [("Generic.Traceback", line)] "", next)
      if continues && !code.isEmpty then return (prompted line (if line.startsWith "   " then 3 else 0), next)
      return (output line, next) }

/-- A session with `psql`. A command ends with a semicolon, or it is one line that starts with a backslash. -/
def postgresSession : Lexer :=
  let prompt := pattern r#"(\S.*?)??[=\-\(\$'"][#>]"#
  let command := pattern r"(\s*)(\\.+?)(\s+)$"
  let commandEnd := pattern r"[\s\S]*;\s*(--.*?)?$"
  let message := pattern r"((?:DEBUG|INFO|NOTICE|WARNING|ERROR|FATAL|HINT|DETAIL|CONTEXT|LINE [0-9]+):)(.*?\n)"
  Session.run {
    lexer := "PsqlRegexLexer"
    -- What the output is, or nothing while there is a command.
    start := (none : Option TokenType)
    read := fun output? code line => do
      if output?.isNone && code.isEmpty && line.startsWith "$" then
        return (.other "BashSessionLexer" line, some "Generic.Output")
      let prompt? ← matchAt? prompt line
      let type := output?.getD "Generic.Output"
      if output?.isSome && prompt?.isNone then
        let some { groups, .. } ← matchAt? message line | return (output line type, type)
        let (_, middle) := (groups.get? 1).getD (0, 0)
        let label := textBetween line 0 middle
        let type : TokenType := if label.startsWith "ERROR" || label.startsWith "FATAL" then "Generic.Error" else type
        return (.output [("Generic.Strong", label), (type, textBetween line middle line.utf8ByteSize)], type)
      let length := prompt?.elim 0 (·.stop)
      let code := code ++ textBetween line length line.utf8ByteSize
      let isFinished := (← matchAt? command code).isSome || (← matchAt? commandEnd code).isSome
      return (prompted line length, if isFinished then some "Generic.Output" else none) }

end Pygments

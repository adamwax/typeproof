import Pygments.Lexer

/-!
# Robot Framework

Each line is a row of cells, with two spaces or a `|` between them. What a cell is depends on the part of the file, and on
the cells before it.
-/

namespace Pygments

/-! ## Variables -/

private structure Variable where
  before : String
  sign : Char
  name : String
  /-- What is in brackets behind a list. -/
  index? : Option String
  rest : String

/-- The first variable in a text, such as `${name}` or `@{list}[0]`. There can be others in its name. -/
private def findVariable? (text : String) (signs : List Char := ['$', '@', '%', '&']) : Option Variable := do
  let characters := text.toList.toArray
  let places := List.range characters.size
  let part (start stop : Nat) := String.ofList (characters.extract start stop).toList
  -- An odd number of backslashes makes a character part of the text.
  let (escaped, _) := characters.foldl (init := (#[], false)) fun (escaped, isEscaped) c =>
    (escaped.push isEscaped, c == '\\' && !isEscaped)
  let isEnd (place : Nat) := characters[place]? == some '}' && escaped[place]? == some false
  let opens (place : Nat) := characters[place + 1]? == some '{' && characters[place]?.any signs.contains
  let last ← places.reverse.find? isEnd
  let start ← places.find? fun place => place + 1 < last && opens place && escaped[place]? == some false
  let sign ← characters[start]?
  let mut depth := 1
  let mut stop := last
  for place in [start + 2:last + 1] do
    if isEnd place then depth := depth - 1 else if opens (place - 1) then depth := depth + 1
    if depth == 0 then
      stop := place
      break
  let hasIndex := depth == 0 && (sign == '@' || sign == '&') && characters[stop + 1]? == some '['
  let close? := if hasIndex then places.find? fun place => place > stop && characters[place]? == some ']' else none
  return {
    before := part 0 start, sign, name := part (start + 2) stop, index? := close?.map (part (stop + 2))
    rest := part (close?.getD stop + 1) characters.size }

private def sign (text : String) : TokenType × String := ("Punctuation", text)

/-- A text in which variables have tokens of their own. If there are too many, the last ones stay as they are. -/
private def withVariables : (most : Nat) → TokenType × String → List (TokenType × String)
  | 0, token => [token]
  | most + 1, (type, text) =>
    match if type == "Comment" || type == "Error" then none else findVariable? text with
    | none => [(type, text)]
    | some { before, sign := c, name, index?, rest } =>
      let inside (start content stop : String) := sign start :: withVariables most ("Name.Variable", content) ++ [sign stop]
      (type, before) :: inside (c.toString ++ "{") name "}" ++ index?.elim [] (inside "[" · "]") ++ withVariables most (type, rest)

/-! ## Cells -/

/-- A name without what does not matter in it. -/
private def normalize (name : String) (others : List Char := []) : String :=
  String.ofList (name.toLower.toList.filter fun c => c != ' ' && !others.contains c)

/-- Whether a cell is a variable that gets a value. -/
private def isAssignment (cell : String) : Bool :=
  let name := (cell.dropSuffix? "=").elim cell (·.trimAscii.copy)
  (findVariable? name ['$', '@', '&']).any fun { before, rest, .. } => before.isEmpty && rest.isEmpty

private structure Settings where
  /-- The names of those that have a keyword and its arguments. -/
  calls : List String
  /-- The names of those that have a library or a file. -/
  imports : List String := []
  others : List String

/-- What cells are that belong together. -/
private inductive Cells where
  | comment
  | variable
  | call
  /-- Arguments of a keyword that a template has. -/
  | arguments
  | loop
  | setting (settings : Settings)

/-- The name of a keyword or a test. It can be a sentence such as `Given a user`. -/
private def sentence (type : TokenType) (cell : String) : List (TokenType × String) :=
  let start := (cell.takeWhile (· != ' ')).copy
  if start != cell && ["given", "when", "then", "and", "but"].contains start.toLower then
    [("Generic.Emph", start ++ " "), (type, (cell.drop (start.length + 1)).copy)]
  else [(type, cell)]

/-- The tokens of a cell that comes after others. -/
private def Cells.tokens (cells : Cells) (before : Array String) (cell : String) : List (TokenType × String) :=
  let (keyword, argument) : TokenType × TokenType := ("Name.Function", "Literal.String")
  match cells with
  | .comment => [("Comment", cell)]
  | .variable => [if !before.isEmpty then (argument, cell) else if isAssignment cell then sign cell else ("Error", cell)]
  | .call =>
    if !before.all isAssignment then [(argument, cell)]
    else if isAssignment cell then [sign cell]
    else sentence keyword cell
  | .arguments => [(argument, cell)]
  | .loop => [if before.any fun cell => ["IN", "IN RANGE"].contains cell.toUpper then (argument, cell) else sign cell]
  | .setting { calls, imports, others } =>
    let name := normalize (before[0]?.getD cell)
    let type : TokenType := match before.size with
      | 0 => if (calls ++ imports ++ others).contains name then "Keyword.Namespace" else "Error"
      | 1 => if calls.contains name then keyword else if imports.contains name then "Name.Namespace" else argument
      | _ => argument
    [(type, cell)]

/-! ## Files -/

/-- A part of a file. A line such as `*** Settings ***` starts it. -/
private inductive Part where
  | unknown | settings | variables | tests | keywords
deriving BEq

private def partOf (heading : String) : Part :=
  match normalize heading ['*'] with
  | "settings" | "setting" | "metadata" => .settings
  | "variables" | "variable" => .variables
  | "testcases" | "testcase" | "tasks" | "task" => .tests
  | "keywords" | "keyword" | "userkeywords" | "userkeyword" => .keywords
  | _ => .unknown

private def fileSettings : Settings where
  calls := ["suitesetup", "suiteprecondition", "suiteteardown", "suitepostcondition", "testsetup", "tasksetup", "testprecondition",
    "testteardown", "taskteardown", "testpostcondition", "testtemplate", "tasktemplate"]
  imports := ["library", "resource", "variables"]
  others := ["documentation", "metadata", "forcetags", "defaulttags", "testtimeout", "tasktimeout"]

private def testSettings : Settings where
  calls := ["[setup]", "[precondition]", "[teardown]", "[postcondition]", "[template]"]
  others := ["[documentation]", "[tags]", "[timeout]"]

private def keywordSettings : Settings where
  calls := ["[teardown]"]
  others := ["[documentation]", "[arguments]", "[return]", "[timeout]", "[tags]"]

/-- What the lexer knows about the lines before. -/
private structure File where
  part : Part := .unknown
  /-- Whether the settings have a template for all tests. -/
  hasTemplate : Bool := false
  /-- Whether this test has one, if it says that itself. -/
  ownTemplate? : Option Bool := none
  cells : Cells := .comment
  before : Array String := #[]

/-- What the cells of a new row are. -/
private def File.newCells (file : File) : Cells :=
  match file.part with
  | .unknown => .comment
  | .settings => .setting fileSettings
  | .variables => .variable
  | .tests => if file.ownTemplate?.getD file.hasTemplate then .arguments else .call
  | .keywords => .call

private def isEmptyCell (cell : String) : Bool := cell.isEmpty || cell == "\\"

private def isTemplate (cell : String) : Bool := !["", "\\", "none", "${empty}"].contains (normalize cell)

/-- The tokens of a cell. The state before its row is `last`, because a row can go on with that one. -/
private def readCell (last : File) (index : Nat) (isFirst : Bool) (cell : String) : StateM File (List (TokenType × String)) := do
  let { part, .. } ← get
  let isTest := part == .tests || part == .keywords
  if cell == "..." && isFirst && part != .unknown && (index > 0 || !isTest) then
    modify ({ · with cells := last.cells, before := last.before })
    return [sign cell]
  let isSetting := isTest && index == 1 && cell.startsWith "[" && cell.endsWith "]"
  if isTest && index == 0 then
    unless cell.isEmpty do modify ({ · with ownTemplate? := none })
    return sentence "Generic.Subheading" cell
  if isTest && index == 1 then
    if isEmptyCell cell then return [sign cell]
    if isSetting then modify ({ · with cells := .setting (if part == .tests then testSettings else keywordSettings) })
    if normalize cell == "[template]" then modify ({ · with ownTemplate? := some false })
    if cell.startsWith ":" && normalize cell [':'] == "for" then modify ({ · with cells := .loop })
  let { cells, before, .. } ← get
  modify ({ · with before := before.push cell })
  match part, before.map (normalize ·) with
  | .settings, #["testtemplate"] => modify ({ · with hasTemplate := isTemplate cell })
  | .tests, #["[template]"] => modify ({ · with ownTemplate? := some (isTemplate cell) })
  | _, _ => pure ()
  if !isSetting then return cells.tokens before cell
  return sign "[" :: (cells.tokens before cell).map (fun (type, _) => (type, ((cell.drop 1).dropEnd 1).copy)) ++ [sign "]"]

private def blanks : Thunk Regex := pattern " {2,}"
private def bars : Thunk Regex := pattern r"(?:^|(?<= )| +)\|(?: +|$)"

/-- The cells of a row, each with what is in front of it. -/
private def cellsOf (row : String) : LexerM (List (String × String)) := do
  let hasBars := row.startsWith "| "
  let separators ← matchesIn (if hasBars then bars else blanks) row
  let separators := if hasBars && !separators.isEmpty then separators else #[{ start := 0, stop := 0 }] ++ separators
  let stops := (separators.toList.drop 1).map (·.start) ++ [row.utf8ByteSize]
  return (separators.toList.zip stops).map fun ({ start, stop, .. }, stop') => (textBetween row start stop, textBetween row stop stop')

def robotFramework : Lexer := fun _ _ text => do
  let mut file : File := {}
  let mut tokens : List (TokenType × String) := []
  for line in linesOf text lineEnds do
    let last := file
    file := { file with cells := file.newCells, before := #[] }
    let mut separator : TokenType := "Punctuation"
    let mut isHeading := false
    let mut isFirst := true
    let mut row : List (TokenType × String) := []
    for (blank, cell) in ← cellsOf (line.dropEndWhile lineEnds.contains).copy, index in [0:line.length] do
      row := row ++ [(separator, blank)]
      if cell.startsWith "#" then separator := "Comment"
      else if index == 0 && cell.startsWith "*" then
        isHeading := true
        file := { file with part := partOf cell }
        file := { file with cells := file.newCells }
      if separator == "Comment" || isHeading then
        let type : TokenType := if separator == "Comment" then separator else "Generic.Heading"
        row := row ++ [(type, cell)]
      else
        let (cells, after) := (readCell last index isFirst cell).run file
        row := row ++ cells
        file := after
        isFirst := isFirst && isEmptyCell cell
    tokens := (row ++ [(separator, "\n")]).foldl (init := tokens) fun tokens token => (withVariables 300 token).reverse ++ tokens
  return tokensOf tokens.reverse

end Pygments

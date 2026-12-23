import Biber.Glob
import Biber.Replacement
import Latex.Perl.Syntax
import Std.Data.HashMap

/-!
# What a program in Perl would do

This follows a program and works out what its variables are, as far as that depends on nothing but the program and the names of some
files. Nothing is run. A command for the system is only noted, and what it would give is not known.
-/

namespace Latex.Perl

open Biber (Glob.expand Match Regex Replacement.expand)

/-- The texts that an expression stands for. One that is `none` could be anything. An undefined value has no texts. -/
abbrev Value := List (Option String)

namespace Value

/-- Something that is not known here. -/
def unknown : Value := [none]

/-- All texts of a value, if they are known. -/
def texts? (value : Value) : Option (List String) := value.mapM id

/-- What a value is as a single text, if that is known. -/
def text? : Value → Option String
  | [] => some ""
  | text? :: _ => text?

/-- Whether a condition with this value holds, if that is known. -/
def holds? (value : Value) : Option Bool := value.text?.map fun text => !text.isEmpty && text != "0"

private def ofBool (holds : Bool) : Value := [some (if holds then "1" else "")]

private def ofBool? (holds? : Option Bool) : Value := holds?.elim unknown ofBool

private def not (value : Value) : Value := ofBool? (value.holds?.map (!·))

end Value

structure Variable where
  value : Value
  /-- The line of the statement that gave it this value. -/
  line : Nat

/-- What is known of a program after some of its statements. -/
structure Program where
  /-- The files that the program can find, by their paths. -/
  files : List String := []
  /-- The variables by their names, such as `$pdf_mode`, `@default_files` and `$ENV{TZ}`. -/
  variables : Std.HashMap String Variable := {}
  functions : Std.HashMap String (List Statement) := {}
  /-- What it has the system run: either a line for the shell, or a program and its arguments. Each comes with its line. -/
  commands : Array (Nat × Value) := #[]
  line : Nat := 0
  /-- Whether nobody knows here if what comes next is done at all. -/
  isUncertain : Bool := false
  /-- What the function gives back that is at its end, if there is one. -/
  result? : Option Value := none
  /-- The value of the statement before. A function gives this back if it does not say what. -/
  last : Value := .unknown
  /-- What the variables were that are new in the block, the last one first. They are that again after it. -/
  hidden : List (String × Option Variable) := []
  /-- How much more it can do. After that, it is not followed any further. This is for programs that somebody has written to keep a
  server busy, as are all other limits here. -/
  steps : Nat := 100000
  /-- How many more functions can be called. Some call each other without end, and each takes some of the stack. -/
  calls : Nat := 100

/-- Functions that a program has from elsewhere. -/
abbrev Library := String → Option (Value → StateM Program Value)

namespace Program

/-- What a variable is, by its name. An element of a hash can have come with all others. -/
def valueOf (program : Program) (name : String) : Value :=
  let known (name : String) : Option Value := program.variables[name]?.map (·.value)
  let inHash : Option Value := do
    let [hash, key] := name.splitOn "{" | none
    let pairs ← known s!"%{hash.drop 1}"
    let some _ := pairs.texts? | return .unknown
    return ((pairs.zip (pairs.drop 1)).filter (·.1 == some (key.dropEnd 1).copy)).getLast?.elim [] ([·.2])
  ((known name) <|> inHash).getD []

/-- Takes something from what the program can still do. Returns whether it goes on. -/
private def spend (steps : Nat) : StateM Program Bool :=
  modifyGet fun program => (program.steps != 0, { program with steps := program.steps - steps })

/-- The most bytes that a text can have, and the most texts in a value. Each line could double what the one before has made. -/
private def limits : Nat × Nat := (10000, 1000)

/-- Gives a variable a value, unless nobody knows whether that happens. -/
def set (name : String) (value : Value) : StateM Program Unit :=
  modify fun program =>
    let isLarge := limits.2 < value.length || value.any (·.any (limits.1 < ·.utf8ByteSize))
    let value := if isLarge || program.isUncertain && program.valueOf name != value then .unknown else value
    { program with variables := program.variables.insert name { value, line := program.line } }

/-- Notes a command for the system, and takes it to work. -/
def command (words : Value) : StateM Program Value := do
  modify fun program => { program with commands := program.commands.push (program.line, words) }
  return [some "0"]

/-- Makes a variable a new one for the rest of the block. -/
private def hide (name : String) : StateM Program Unit :=
  modify fun program => { program with
    hidden := (name, program.variables[name]?) :: program.hidden, variables := program.variables.erase name }

/-- Does something in a block of its own. -/
private def inBlock {α : Type} (action : StateM Program α) : StateM Program α := do
  let outer := (← get).hidden
  modify ({ · with hidden := [] })
  let result ← action
  modify fun program => { program with
    hidden := outer
    variables := program.hidden.foldl (init := program.variables) fun variables (name, before?) =>
      before?.elim (variables.erase name) (variables.insert name) }
  return result

/-- Does something in a block of its own, with a new variable. -/
private def locally {α : Type} (name : String) (value : Value) (action : StateM Program α) : StateM Program α :=
  inBlock do hide name; set name value; action

/-- Texts with another one between them. -/
private def joined? (texts : List (Option String)) (separator : String := "") : Option String := do
  let texts ← texts.mapM id
  guard ((texts.map (·.utf8ByteSize + separator.utf8ByteSize)).sum ≤ 2 * limits.1)
  return separator.intercalate texts

end Program

/-! ## Texts -/

/-- Whether an expression, or what takes the place of a match, has a variable in it. Its value is not looked up here. -/
private def hasVariable (text : String) : Bool :=
  let text := text.toList
  (text.zip (text.drop 1)).any fun (sign, c) => (sign == '$' || sign == '@') && (c.isAlpha || c == '_' || c == '{')

/-- How many steps a regular expression can take for a text, and how much of what the program can do that counts for. -/
private def stepsOfRegex : Nat := 20000
private def costOfRegex : Nat := 1000

private def regex? (expression flags : String) : Option Regex := do
  guard (!hasVariable expression && expression.utf8ByteSize ≤ 1000)
  (Regex.parse s!"(?{String.ofList (flags.toList.filter ("imsx".contains ·))}){expression}").toOption

/-- What `s/a/b/` makes of a text, if that is known. -/
private def changed? (expression replacement flags text : String) : Option String := do
  guard (!hasVariable replacement && !flags.contains 'e' && text.utf8ByteSize * replacement.utf8ByteSize ≤ 1000000)
  let regex ← regex? expression flags
  if flags.contains 'g' then return ← (regex.replace text (Replacement.expand replacement) stepsOfRegex).toOption
  let some found ← (regex.first? text stepsOfRegex).toOption | return text
  let part (start stop : Nat) : String := .ofList (found.text.extract start stop).toList
  return part 0 found.start ++ (← (Replacement.expand replacement found).toOption) ++ part found.stop found.text.size

/-- The folder of a path, with the slash at its end, and the name there. -/
private def parsed (path : String) : String × String :=
  let name := (path.splitOn "/").getLastD ""
  let folder := (path.dropEnd name.length).copy
  (if folder.isEmpty then "./" else folder, name)

private def withoutSlash (path : String) : String := if path == "/" then path else (path.dropEndWhile (· == '/')).copy

/-- What compares two texts, or two numbers. -/
private def compare? (sign : String) (one other : String) : Option Bool :=
  let number? (text : String) : Option Int := if text.isEmpty then some 0 else text.toInt?
  let numbers (holds : Int → Int → Bool) : Option Bool := return holds (← number? one) (← number? other)
  match sign with
  | "eq" => some (one == other)
  | "ne" => some (one != other)
  | "==" => numbers (· == ·)
  | "!=" => numbers (· != ·)
  | "<" => numbers (· < ·)
  | ">" => numbers (· > ·)
  | "<=" => numbers (· ≤ ·)
  | ">=" => numbers (· ≥ ·)
  | _ => none

/-! ## Parts of an expression -/

private def isOneOf (signs : List String) : Node → Bool
  | .sign sign | .word sign => signs.contains sign
  | _ => false

/-- Divides an expression at the first of some operators. -/
private def divide (signs : List String) (nodes : List Node) : Option (List Node × String × List Node) := do
  match nodes.span (!isOneOf signs ·) with
  | (left@(_ :: _), .sign sign :: right) | (left@(_ :: _), .word sign :: right) => return (left, sign, right)
  | _ => none

/-- Divides an expression at the last of some operators. -/
private def divideLast (signs : List String) (nodes : List Node) : Option (List Node × String × List Node) := do
  let (right, sign, left) ← divide signs nodes.reverse
  guard !left.isEmpty
  return (left.reverse, sign, right.reverse)

/-- Functions that take a single value, so that an operator can come after it. -/
private def withOneValue : List String :=
  ["defined", "undef", "scalar", "ref", "exists", "delete", "lc", "uc", "length", "shift", "pop", "quotemeta", "chomp", "glob"]

/-- Functions that people call without any argument. -/
private def withoutValue : List String := ["undef", "shift", "pop", "getcwd", "cwd", "time", "localtime", "wantarray"]

/-- Whether a word is a function that takes everything after it, because there are no parentheses. -/
private def takesRest (word : String) (next : Node) : Bool :=
  !(["my", "our", "local", "not", "x", "eq", "ne"] ++ withOneValue).contains word && !word.startsWith Char.isDigit && match next with
    | .variable _ | .text _ | .joined _ | .other | .word _ => !isOneOf ["x", "eq", "ne", "and", "or"] next
    | _ => false

/-- Whether something is a function or a test for files that takes everything after it up to a comparison, over dots too. -/
private def takesDots : Node → Node → Bool
  | .word function, next => withOneValue.contains function && !(next matches .list _ | .sign _)
  | .sign "-", .word test => test.length = 1
  | _, _ => false

/-- The expressions between the commas of a list. -/
private def items (nodes : List Node) : List (List Node) :=
  go nodes []
where
  go : List Node → List Node → List (List Node)
    | [], [] => []
    | [], item => [item.reverse]
    | node :: rest, item =>
      if isOneOf [",", "=>"] node && !hasCall item then item.reverse :: go rest [] else go rest (node :: item)
  /-- Whether a function in an item takes what comes after the comma, too. -/
  hasCall (item : List Node) : Bool :=
    (item.zip (item.drop 1)).any fun | (next, .word word) => takesRest word next | _ => false

/-- Whether some words are anywhere in a node. -/
private partial def mentions (words : List String) (node : Node) : StateM Program Bool := do
  discard <| Program.spend 1
  match node with
  | .word word => return words.contains word
  | .list nodes | .index nodes => nodes.anyM (mentions words)
  | .block statements => statements.anyM (·.2.anyM (mentions words))
  | _ => return false

/-- The functions that some statements define, in whichever block that is. They are there from the start. -/
private partial def functionsIn (statements : List Statement) : List (String × List Statement) :=
  statements.flatMap fun (_, nodes) =>
    let inner := nodes.flatMap fun | .block statements => functionsIn statements | _ => []
    match nodes with
    | .word "sub" :: .word name :: rest => match rest.getLast? with
      | some (.block body) => (name, body) :: inner
      | _ => inner
    | _ => inner

section

variable (library : Library)

mutual

/-- Does something of which nobody knows whether the program does it. -/
private partial def uncertainly {α : Type} (action : StateM Program α) : StateM Program α := do
  let before := (← get).isUncertain
  modify ({ · with isUncertain := true })
  let result ← action
  modify ({ · with isUncertain := before, last := .unknown })
  return result

/-- Works out an expression, and does what it says besides. -/
private partial def evaluate (nodes : List Node) : StateM Program Value := do
  unless ← Program.spend nodes.length do return .unknown
  for signs in [["or", "xor"], ["and"]] do
    if let some (left, sign, right) := divideLast signs nodes then return ← choose left sign right
  match nodes with
  | .word "not" :: rest => return (← evaluate rest).not
  | .word "return" :: rest =>
    let value ← evaluate rest
    modify fun program => if program.isUncertain then program else { program with result? := some value }
    return value
  | .word function :: rest@(next :: _) => if takesRest function next then return ← call function rest
  | _ => pure ()
  let parts := items nodes
  if 1 < parts.length then return (← parts.mapM evaluate).flatten
  if let some (target, sign, right) := divide ["=", ".=", "||=", "//=", "&&=", "+=", "-=", "*=", "/=", "|="] nodes then
    let value ← match sign with
      | "=" => evaluate right
      | ".=" => join [← evaluate target, ← evaluate right]
      | "||=" => choose target "||" right
      | "//=" => choose target "//" right
      | "&&=" => choose target "&&" right
      | _ => discard (evaluate right); pure .unknown
    -- A list gets the groups of a match, and not whether there is one.
    let takesGroups := target.getLast?.any (· matches .list _) && right.any (isOneOf ["=~"])
    assign target (if takesGroups then .unknown else value)
    return value
  if let some (condition, _, rest) := divide ["?"] nodes then
    let (yes, no) := match divide [":"] rest with
      | some (yes, _, no) => (yes, no)
      | none => (rest, [])
    match ← holds? condition with
    | some holds => return ← evaluate (if holds then yes else no)
    | none =>
      let yes ← uncertainly (evaluate yes)
      return if (← uncertainly (evaluate no)) == yes then yes else .unknown
  for signs in [["||", "//"], ["&&"]] do
    if let some (left, sign, right) := divideLast signs nodes then return ← choose left sign right
  if let some (left, sign, right) := divideLast ["==", "!=", "eq", "ne", "<", ">", "<=", ">="] nodes then
    let one ← scalar? left
    let other ← scalar? right
    return .ofBool? do compare? sign (← one) (← other)
  if let some place := (nodes.zip (nodes.drop 1)).findIdx? fun (node, next) => takesDots node next then
    let value ← match nodes.drop place with
      | .word function :: rest => call function rest
      | rest => term rest
    if place = 0 then return value
    return ← evaluate (nodes.take place ++ [value.text?.elim .other .text])
  if let some (left, _, right) := divideLast ["."] nodes then return ← join [← evaluate left, ← evaluate right]
  if let some (left, sign, right) := divideLast ["=~", "!~"] nodes then
    let value ← compare left right
    return if sign == "!~" then value.not else value
  if nodes.any (isOneOf ["++", "--"]) then
    assign (nodes.filter (!isOneOf ["++", "--"] ·)) .unknown
    return .unknown
  term nodes
where
  join (values : List Value) : StateM Program Value :=
    return [Program.joined? (values.map (·.text?))]

/-- Works out an expression where Perl wants a single value. A list of values is their number there. -/
private partial def scalar? (nodes : List Node) : StateM Program (Option String) := do
  let value ← evaluate nodes
  let isList := match nodes with | [.variable name] => name.startsWith "@" | _ => false
  return if isList then value.texts?.map (toString ·.length) else value.text?

/-- Whether a condition holds, if that is known. -/
private partial def holds? (condition : List Node) : StateM Program (Option Bool) :=
  return Value.holds? [← scalar? condition]

/-- Compares a text with a regular expression, or changes it. The groups of a match are variables after that. -/
private partial def compare (target right : List Node) : StateM Program Value := do
  unless ← Program.spend costOfRegex do return .unknown
  let text? := (← evaluate target).text?
  -- In `($x = $y) =~ s/a/b/`, it is `$x` that changes.
  let target := match target with
    | [.list nodes] => (divide ["="] nodes).elim target (·.1)
    | _ => target
  match right with
  | [.pattern expression flags] =>
    let found? := do ((← regex? expression flags).first? (← text?) stepsOfRegex).toOption
    if found?.join.isSome || found?.isNone then
      for group in [1:10] do Program.set s!"${group}" (found?.join.elim .unknown fun found => [some (found.group group)])
    return .ofBool? (found?.map (·.isSome))
  | [.change expression replacement flags] =>
    let new? := do changed? expression replacement flags (← text?)
    if flags.contains 'r' then return [new?]
    assign target [new?]
    return .ofBool? do return (← new?) != (← text?)
  | _ =>
    assign target .unknown
    return .unknown

/-- Works out two expressions with an operator such as `||` between them. The second only counts if the first leaves that open. -/
private partial def choose (left : List Node) (sign : String) (right : List Node) : StateM Program Value := do
  let value ← evaluate left
  let goesOn? := match sign with
    | "//" => if value.isEmpty then some true else (value.text?).map fun _ => false
    | "||" | "or" | "xor" => value.holds?.map (!·)
    | _ => value.holds?
  match goesOn? with
  | some true => evaluate right
  | some false => return value
  | none =>
    discard <| uncertainly (evaluate right)
    return .unknown

/-- Works out an expression without operators between its parts. -/
private partial def term (nodes : List Node) : StateM Program Value := do
  let program ← get
  match nodes with
  | [] => return []
  | [.text text] => return [some text]
  | [.joined parts] =>
    let texts ← parts.mapM fun part => do
      let value ← evaluate part
      return if part matches [.variable _] then Program.joined? value " " else value.text?
    return [Program.joined? texts]
  | [.pattern ..] | [.change ..] => compare [.variable "$_"] nodes
  | .word "our" :: rest => evaluate rest
  | .word "my" :: rest | .word "local" :: rest => assign nodes []; evaluate rest
  | [.word "do", .block statements] | [.word "eval", .block statements] => Program.inBlock (run statements); return .unknown
  -- A function of a module can be called through its name.
  | .word _ :: .sign "->" :: rest@(.word _ :: _) => term rest
  | .word function :: .list arguments :: [] => call function arguments
  | [.word word] =>
    let isFunction := withoutValue.contains word || (library word).isSome || program.functions.contains word
    if isFunction then call word [] else return [some word]
  | .word function :: rest => if withOneValue.contains function then call function rest else return .unknown
  | .sign "!" :: rest => return (← evaluate rest).not
  | .sign "-" :: .word test :: rest =>
    if test.startsWith Char.isDigit then return if rest.isEmpty then [some s!"-{test}"] else .unknown
    let path := (← evaluate rest).text?
    let isFile := path.map fun path => program.files.contains (inFolder path)
    let isFolder := path.map fun path => program.files.any (·.startsWith s!"{inFolder path}/")
    return match test with
      | "f" => .ofBool? isFile
      | "d" => .ofBool? isFolder
      | "e" | "r" => .ofBool? do return (← isFile) || (← isFolder)
      | _ => if isFile == some false then .ofBool false else .unknown
  | [.list nodes] => evaluate nodes
  | [.list nodes, .index place] => return element (← evaluate nodes) (← evaluate place)
  | .variable name :: rest =>
    if let some function := name.dropPrefix? "&" then
      return ← call function.copy (match rest with | [.list arguments] => arguments | _ => [])
    if let some array := name.dropPrefix? "$#" then
      return [(program.valueOf s!"@{array}").texts?.map fun texts => toString ((texts.length : Int) - 1)]
    if let [.index place] := rest then return element (program.valueOf s!"@{name.drop 1}") (← evaluate place)
    let value := (← nameOf? nodes).elim .unknown program.valueOf
    return if ← Program.spend value.length then value else .unknown
  | _ => return .unknown
where
  inFolder (path : String) : String := withoutSlash (path.dropPrefix "./").copy
  element (value : Value) (place : Value) : Value :=
    match value.texts?, place.text?.bind (·.toInt?) with
    | some texts, some place => (texts[(if place < 0 then texts.length + place else place).toNat]?.map some).toList
    | _, _ => .unknown

/-- The name of the variable that an expression stands for, or of an element of a hash. -/
private partial def nameOf? : List Node → StateM Program (Option String)
  | .word "my" :: rest | .word "our" :: rest | .word "local" :: rest => nameOf? rest
  | [.variable name] => return some name
  | [.variable name, .block [(_, key)]] => do
    let key? ← match key with
      | [.word key] => pure (some key)
      | _ => (·.text?) <$> evaluate key
    -- What is in braces right after the sign is the name of the variable.
    return key?.map fun key => if name == "$" || name == "@" then s!"{name}{key}" else s!"{name}\{{key}}"
  | _ => return none

/-- Gives what is on the left of an equals sign its value. -/
private partial def assign (target : List Node) (value : Value) : StateM Program Unit := do
  unless ← Program.spend target.length do return
  match target with
  | .word "our" :: rest => assign rest value
  | .word "my" :: rest | .word "local" :: rest =>
    for target in items (match rest with | [.list targets] => targets | _ => rest) do (← nameOf? target).forM Program.hide
    assign rest value
  | [.list targets] =>
    let mut left := value
    for target in items targets do
      if target matches [.variable _] then
        let isArray := (← nameOf? target).any (·.startsWith "@")
        assign target (if isArray || value.texts?.isNone then left else left.take 1)
        left := if isArray then [] else left.drop 1
  | _ => (← nameOf? target).forM (Program.set · value)

/-- Calls a function. The names of modules before it do not matter. -/
private partial def call (function : String) (arguments : List Node) : StateM Program Value := do
  let function := (function.splitOn "::").getLastD ""
  match function, items arguments with
  | "push", target :: rest | "unshift", target :: rest =>
    let more := (← rest.mapM evaluate).flatten
    let before ← evaluate target
    assign target (if function == "push" then before ++ more else more ++ before)
    return .unknown
  | "shift", rest | "pop", rest =>
    let target := rest.headD [.variable "@_"]
    let all ← evaluate target
    if all.texts?.isNone then return .unknown
    assign target (if function == "shift" then all.drop 1 else all.dropLast)
    return (if function == "shift" then all.head? else all.getLast?).toList
  | "defined", [[.variable name]] =>
    if let some name := name.dropPrefix? "&" then
      return .ofBool ((library name.copy).isSome || (← get).functions.contains name.copy)
  | "undef", targets =>
    for target in targets do assign target []
    return []
  | "scalar", [item] => return [← scalar? item]
  | _, _ => pure ()
  let values : Value := (← (items arguments).mapM fun
    | [.word word] => if withoutValue.contains word then call word [] else pure [some word]
    | item => evaluate item).flatten
  let text? := values.text?
  let files := (← get).files.toArray
  let steps := match function with
    | "glob" => files.size
    | "basename" | "fileparse" => costOfRegex * values.length
    | _ => values.length
  unless ← Program.spend steps do return .unknown
  match function, values with
  | "defined", _ | "exists", _ => return if values.isEmpty then .ofBool false else .ofBool? (text?.map fun _ => true)
  | "lc", _ => return [text?.map (·.toLower)]
  | "uc", _ => return [text?.map (·.toUpper)]
  | "length", _ => return if values.isEmpty then [] else [text?.map (toString ·.length)]
  | "join", separator :: rest => return [separator.bind (Program.joined? rest ·)]
  | "glob", _ => return text?.elim .unknown fun pattern => (Glob.expand pattern files).map some
  | "getcwd", _ | "cwd", _ => return [some "."]
  | "abs_path", _ | "realpath", _ | "rel2abs", _ | "canonpath", _ => return values.take 1
  | "catfile", _ | "catdir", _ => return [Program.joined? values "/"]
  | "dirname", _ => return [text?.map fun path => withoutSlash (parsed (withoutSlash path)).1]
  | "basename", _ => return [text?.map fun path => (withoutEnding (parsed (withoutSlash path)).2 (values.drop 1)).1]
  | "fileparse", _ =>
    let some path := text? | return .unknown
    let (folder, name) := parsed path
    let (name, ending) := withoutEnding name (values.drop 1)
    return [some name, some folder, some ending]
  | "system", _ | "exec", _ => return ← Program.command values
  | _, _ => pure ()
  if let some body := (← get).functions[function]? then return ← callOwn body values
  (library function).elim (return .unknown) (· values)
where
  /-- Takes one of some endings from a name. They are regular expressions. -/
  withoutEnding (name : String) (endings : Value) : String × String :=
    let found? := endings.findSome? fun ending => do
      let found ← ((← regex? s!"(?:{← ending})$" "").first? name stepsOfRegex).toOption.join
      return found.group 0
    let ending := found?.getD ""
    ((name.dropEnd ending.length).copy, ending)

/-- Calls a function that the program defines. -/
private partial def callOwn (body : List Statement) (arguments : Value) : StateM Program Value := do
  let before ← get
  if before.calls = 0 then return .unknown
  set { before with calls := before.calls - 1, result? := none }
  let result ← Program.locally "@_" arguments do
    run body
    let { result?, last, .. } ← get
    return result?.getD last
  modify ({ · with result? := before.result?, line := before.line })
  return result

/-- Does some statements one after the other, up to the end of the function. -/
private partial def run (statements : List Statement) : StateM Program Unit := do
  -- Whether one of the blocks of an `if` was the right one so far.
  let mut found? : Option Bool := some false
  for (line, nodes) in statements do
    if (← get).result?.isSome || !(← Program.spend 1) then return
    modify ({ · with line, last := .unknown })
    match nodes with
    | .word "sub" :: .word _ :: _ => pure ()
    | .word "if" :: .list condition :: .block body :: _ => found? ← doIf (← holds? condition) body
    | .word "unless" :: .list condition :: .block body :: _ => found? ← doIf ((← holds? condition).map (!·)) body
    | .word "elsif" :: .list condition :: .block body :: _ =>
      match found? with
      | some true => pure ()
      | some false => found? ← doIf (← holds? condition) body
      | none => if (← holds? condition) != some false then uncertainly (Program.inBlock (run body))
    | [.word "else", .block body] => discard <| doIf (found?.map (!·)) body
    | .word "BEGIN" :: .block body :: _ | [.block body] => Program.inBlock (run body)
    | .word word :: rest =>
      if ["use", "no", "package", "require", "END", "elsif"].contains word then pure ()
      else if ["for", "foreach", "while", "until"].contains word then
        if let some (.block body) := rest.getLast? then loop word rest.dropLast body
      else expression nodes
    | _ => expression nodes
where
  /-- Does a block if a condition holds, and maybe if nobody knows that. Returns whether it did. -/
  doIf (holds? : Option Bool) (body : List Statement) : StateM Program (Option Bool) := do
    match holds? with
    | some true => Program.inBlock (run body)
    | some false => pure ()
    | none => uncertainly (Program.inBlock (run body))
    return holds?
  /-- Does a block for each value of a list. If nobody knows how often it is done, it may be done once, for any value. -/
  loop (word : String) (head : List Node) (body : List Statement) : StateM Program Unit := do
    let (name, nodes) := match head.filter (!isOneOf ["my", "our"] ·) with
      | [.variable name, .list nodes] => (name, nodes)
      | [.list nodes] => ("$_", nodes)
      | _ => ("$_", [.other])
    let isKnown := ["for", "foreach"].contains word && !nodes.any (isOneOf [";"]) &&
      !(← mentions ["last", "next", "redo"] (.block body))
    let values ← if isKnown then evaluate nodes else pure .unknown
    if values.texts?.isSome && values.length ≤ 100 then
      for value in values do Program.locally name [value] (run body)
      modify ({ · with last := .unknown })
    else uncertainly (Program.locally name .unknown (run body))
  expression (nodes : List Node) : StateM Program Unit := do
    let some (action, word, condition) := divide ["if", "unless", "for", "foreach", "while", "until"] nodes
      | let value ← evaluate nodes; modify ({ · with last := value })
    if word == "if" || word == "unless" then
      match (← holds? condition).map (· == (word == "if")) with
      | some true => discard (evaluate action)
      | some false => pure ()
      | none => discard <| uncertainly (evaluate action)
    else loop word [.list condition] [((← get).line, action)]

end

/-- Follows a program to its end. -/
def Program.follow (program : Program) (statements : List Statement) : Program :=
  ((run library statements).run { program with functions := .ofList (functionsIn statements) }).2

/-- What the program has the system run if one of its functions is called. -/
def Program.commandsOf (program : Program) (function : String) (arguments : Value) : Option (Array (Nat × Value)) := do
  let body ← program.functions[function]?
  return ((callOwn library body arguments).run { program with commands := #[], steps := 10000 }).2.commands

end

end Latex.Perl

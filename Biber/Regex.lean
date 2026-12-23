import Biber.Unicode
import Std.Data.HashSet

/-!
# Perl's regular expressions

Styles and documents use them in source maps and to say what to leave out of labels, initials and sorting.
An expression becomes a program for a machine that keeps the choices it can still go back to in an array. So neither a long
text nor deep nesting can overflow the stack, and a limit on the steps ends expressions that would run forever.
-/

namespace Biber

namespace Regex

/-! ## Syntax -/

/-- What a single character may be. -/
structure Class where
  set : CharSet
  isNegated : Bool := false
  ignoresCase : Bool := false

def Class.contains (class_ : Class) (c : Char) : Bool :=
  let { set, isNegated, ignoresCase } := class_
  (set.contains c || ignoresCase && ((Unicode.lower c).any set.contains || (Unicode.upper c).any set.contains)) != isNegated

inductive Assertion
  | textStart | textEnd | lastLineEnd | lineStart | lineEnd | wordBoundary | noWordBoundary
deriving BEq

/-- How often to repeat something first. A possessive repetition never gives back what it has taken. -/
inductive Greed
  | greedy | lazy | possessive
deriving BEq

/-- Which group a reference is for. -/
inductive GroupName
  | number (number : Nat)
  | name (name : String)

inductive Node
  | empty
  | character (class_ : Class)
  | sequence (first second : Node)
  | either (first second : Node)
  | group (number : Nat) (inner : Node)
  | repetition (inner : Node) (least : Nat) (most? : Option Nat) (greed : Greed)
  | assertion (assertion : Assertion)
  | reference (group : GroupName) (ignoresCase : Bool)
  | look (isAhead isNegated : Bool) (inner : Node)
  | atomic (inner : Node)
  /-- `\K`, which moves the start of the match here. -/
  | keep
  | condition (group : GroupName) (yes no : Node)

/-! ## Reading -/

/-- What the modifiers `i`, `m`, `s` and `x` say. -/
private structure Flags where
  ignoresCase : Bool := false
  isMultiline : Bool := false
  dotIsAny : Bool := false
  isSpaced : Bool := false

private structure Reading where
  rest : List Char
  flags : Flags := {}
  groups : Nat := 0
  names : List (String × Nat) := []

private abbrev Reader := StateT Reading (Except String)

private def peek? : Reader (Option Char) := return (← get).rest.head?

private def skip (count : Nat := 1) : Reader Unit :=
  modify fun state => { state with rest := state.rest.drop count }

/-- Whether a text comes next. It is passed over if it does. -/
private def accept (text : String) : Reader Bool := do
  let isNext := text.toList.isPrefixOf (← get).rest
  if isNext then skip text.length
  return isNext

/-- Takes the characters up to another one, which is passed over. -/
private def takeTo (stop : Char) : Reader String := do
  let (text, rest) := (← get).rest.span (· != stop)
  if rest.isEmpty then throw s!"Missing {stop} in regex"
  modify ({ · with rest := rest.drop 1 })
  return .ofList text

private def takeWhile (condition : Char → Bool) (limit : Nat := 1000) : Reader String := do
  let text := ((← get).rest.take limit).takeWhile condition
  skip text.length
  return .ofList text

private def isHexadecimal (c : Char) : Bool :=
  c.isDigit || 'a' <= c && c <= 'f' || 'A' <= c && c <= 'F'

private def numberOf (digits : String) (base : Nat) : Nat :=
  digits.foldl (init := 0) fun n c =>
    base * n + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)

private def characterOf (number : Nat) : Reader Char :=
  if number.isValidChar then return .ofNat number else throw "Code point is not Unicode"

private def one (c : Char) : CharSet := .ofRange c c

private def ofCharacters (text : String) : CharSet :=
  .ofRanges (text.toList.toArray.map fun c => (c.val, c.val))

private def unionOf (names : List String) : CharSet :=
  .ofRanges (names.toArray.flatMap fun name => ((Unicode.property? name).getD {}).ranges)

private def digits : Thunk CharSet := Thunk.mk fun _ => unionOf ["Nd"]

private def horizontalSpace : Thunk CharSet := Thunk.mk fun _ => (unionOf ["Zs"]).union (one '\t')

private def verticalSpace : CharSet := (CharSet.ofRange '\n' '\r').union (ofCharacters "\u0085\u2028\u2029")

/-- Letters, including those in circles, marks, digits, and characters that connect words. -/
def wordCharacters : Thunk CharSet := Thunk.mk fun _ =>
  .ofRanges ((unionOf ["L", "M", "Nd", "Nl", "Pc"]).ranges ++
    #[(0x200C, 0x200D), (0x24B6, 0x24E9), (0x1F130, 0x1F149), (0x1F150, 0x1F169), (0x1F170, 0x1F189)])

/-- The names of character classes that are neither general categories nor scripts. -/
private def classNamed? : String → Option CharSet
  | "any" | "all" | "assigned" => some (CharSet.complement {})
  | "ascii" => some (.ofRange '\x00' '\x7F')
  | "alpha" | "alphabetic" => some (unionOf ["L", "Nl"])
  | "digit" => some digits.get
  | "alnum" => some (unionOf ["L", "Nl", "Nd"])
  | "upper" | "uppercase" => some (unionOf ["Lu"])
  | "lower" | "lowercase" => some (unionOf ["Ll"])
  | "punct" => some ((unionOf ["P"]).union (ofCharacters "$+<=>^`|~"))
  | "space" | "whitespace" | "spaceperl" => some Unicode.spaces.get
  | "blank" | "horizspace" => some horizontalSpace.get
  | "vertspace" => some verticalSpace
  | "word" => some wordCharacters.get
  | "cntrl" | "control" => some (unionOf ["Cc"])
  | "xdigit" | "hexdigit" | "hex" => some (((CharSet.ofRange '0' '9').union (.ofRange 'a' 'f')).union (.ofRange 'A' 'F'))
  | "graph" => some (((unionOf ["C", "Z"]).union Unicode.spaces.get).complement)
  | "print" => some ((unionOf ["C", "Zl", "Zp"]).complement)
  | _ => none

/-- The long names of general categories. -/
private def categoryNamed? (name : String) : Option String :=
  [("letter", "L"), ("casedletter", "LC"), ("uppercaseletter", "Lu"), ("lowercaseletter", "Ll"), ("titlecaseletter", "Lt"),
    ("modifierletter", "Lm"), ("otherletter", "Lo"), ("mark", "M"), ("combiningmark", "M"), ("nonspacingmark", "Mn"),
    ("spacingmark", "Mc"), ("enclosingmark", "Me"), ("number", "N"), ("decimalnumber", "Nd"), ("letternumber", "Nl"),
    ("othernumber", "No"), ("punctuation", "P"), ("connectorpunctuation", "Pc"), ("dashpunctuation", "Pd"),
    ("openpunctuation", "Ps"), ("closepunctuation", "Pe"), ("initialpunctuation", "Pi"), ("finalpunctuation", "Pf"),
    ("otherpunctuation", "Po"), ("symbol", "S"), ("mathsymbol", "Sm"), ("currencysymbol", "Sc"), ("modifiersymbol", "Sk"),
    ("othersymbol", "So"), ("separator", "Z"), ("spaceseparator", "Zs"), ("lineseparator", "Zl"),
    ("paragraphseparator", "Zp"), ("other", "C"), ("format", "Cf"), ("privateuse", "Co"), ("surrogate", "Cs"),
    ("unassigned", "Cn")].lookup name

/-- The characters with a property as `\p{…}` names it. Case, spaces and underscores in the name don't matter. -/
private def propertyNamed? (name : String) : Option CharSet := do
  let name := ((name.splitOn "=").getLast?.getD "").toLower.toList.filter fun c => !" _-".contains c
  let name := String.ofList name
  let name := if name.startsWith "xposix" then (name.drop 6).copy else name
  let find (name : String) : Option CharSet :=
    classNamed? name <|> (categoryNamed? name).bind Unicode.property? <|> Unicode.property? name.capitalize
      <|> Unicode.property? (String.ofList (capitalizeWords name.toList))
  find name <|> if name.startsWith "is" then find (name.drop 2).copy else none
where
  /-- Scripts have names such as `OldItalic` and `NKo`, which are rare enough to only try the usual form. -/
  capitalizeWords (name : List Char) : List Char :=
    match name with
    | 'o' :: 'l' :: 'd' :: c :: rest => 'O' :: 'l' :: 'd' :: c.toUpper :: rest
    | _ => name

/-- Reads the name of a property after `\p` or `\P`. -/
private def property (isNegated : Bool) : Reader CharSet := do
  let name ← if ← accept "{" then takeTo '}' else takeWhile (fun _ => true) (limit := 1)
  let (isNegated, name) := if name.startsWith "^" then (!isNegated, (name.drop 1).copy) else (isNegated, name)
  let some set := propertyNamed? name.trimAscii.copy | throw s!"Can't find Unicode property definition \"{name}\" in regex"
  return if isNegated then set.complement else set

private inductive Escape
  | character (c : Char)
  | set (set : CharSet)

/-- Reads an escape that can be used in and outside of brackets, after its backslash. -/
private def escape (c : Char) : Reader Escape := do
  let negate (set : CharSet) : Escape := .set set.complement
  match c with
  | 'd' => return .set digits.get
  | 'D' => return negate digits.get
  | 'w' => return .set wordCharacters.get
  | 'W' => return negate wordCharacters.get
  | 's' => return .set Unicode.spaces.get
  | 'S' => return negate Unicode.spaces.get
  | 'h' => return .set horizontalSpace.get
  | 'H' => return negate horizontalSpace.get
  | 'v' => return .set verticalSpace
  | 'V' => return negate verticalSpace
  | 'p' => return .set (← property false)
  | 'P' => return .set (← property true)
  | 't' => return .character '\t'
  | 'n' => return .character '\n'
  | 'r' => return .character '\r'
  | 'f' => return .character '\x0C'
  | 'e' => return .character '\x1B'
  | 'a' => return .character '\x07'
  | 'x' =>
    let digits ← if ← accept "{" then takeTo '}' else takeWhile isHexadecimal (limit := 2)
    return .character (← characterOf (numberOf digits.trimAscii.copy 16))
  | 'o' =>
    unless ← accept "{" do throw "Missing braces on \\o{} in regex"
    return .character (← characterOf (numberOf (← takeTo '}') 8))
  | '0' => return .character (← characterOf (numberOf (← takeWhile Char.isDigit (limit := 2)) 8))
  | 'c' =>
    let some c ← peek? | throw "Missing control char name in regex"
    skip
    return .character (.ofNat (c.toUpper.toNat ^^^ 64))
  | _ => return .character c

/-- Reads the members of a set after its bracket, up to the bracket that closes it. -/
private partial def members (known : CharSet) (isFirst : Bool) : Reader CharSet := do
  let some c ← peek? | throw "Unmatched [ in regex"
  if c == ']' && !isFirst then
    skip
    return known
  if c == '[' && [some ':', some '.', some '='].contains (← get).rest[1]? then
    if let some posix ← posixClass? then return ← members (known.union posix) false
  match ← item with
  | .set more => members (known.union more) false
  | .character first =>
    let isRange := (← peek?) == some '-' && !((← get).rest[1]? == some ']' || (← get).rest[1]?.isNone)
    unless isRange do return ← members (known.union (one first)) false
    skip
    match ← item with
    | .character last =>
      if last < first then throw s!"Invalid [] range \"{first}-{last}\" in regex"
      members (known.union (.ofRange first last)) false
    | .set more => members ((known.union (ofCharacters (String.ofList [first, '-']))).union more) false
where
  item : Reader Escape := do
    let some c ← peek? | throw "Unmatched [ in regex"
    skip
    unless c == '\\' do return .character c
    let some c ← peek? | throw "Unmatched [ in regex"
    skip
    if c == 'b' then return .character '\x08'
    if c.isDigit && c != '0' then
      let more ← takeWhile (fun c => '0' <= c && c <= '7') (limit := 2)
      return .character (← characterOf (numberOf (.ofList (c :: more.toList)) 8))
    escape c
  posixClass? : Reader (Option CharSet) := do
    let before ← get
    skip 2
    let isNegated ← accept "^"
    let name ← takeWhile Char.isAlpha
    if ← accept ":]" then
      let some set := classNamed? name | throw s!"POSIX class [:{name}:] unknown in regex"
      return some (if isNegated then set.complement else set)
    set before
    return none

private def bracket : Reader Class := do
  let isNegated ← accept "^"
  return { set := ← members {} true, isNegated, ignoresCase := (← get).flags.ignoresCase }

/-- Passes over white space and comments if the expression may have them. -/
private partial def skipSpace : Reader Unit := do
  if ← accept "(?#" then
    discard <| takeTo ')'
    return ← skipSpace
  if !(← get).flags.isSpaced then return
  match ← peek? with
  | some '#' =>
    discard <| takeWhile (· != '\n') (limit := 100000)
    skipSpace
  | some c =>
    if c.isWhitespace then
      skip
      skipSpace
  | none => return

/-- Reads how often something may come, such as `*` or `{2,3}`. -/
private def quantifier? : Reader (Option (Nat × Option Nat × Greed)) := do
  skipSpace
  let bounds? ← match ← peek? with
    | some '*' => skip; pure (some (0, none))
    | some '+' => skip; pure (some (1, none))
    | some '?' => skip; pure (some (0, some 1))
    | some '{' => braces?
    | _ => pure none
  let some (least, most?) := bounds? | return none
  if most?.any (· < least) then throw "Can't do {n,m} with n > m in regex"
  let greed ← if ← accept "?" then pure .lazy else if ← accept "+" then pure .possessive else pure Greed.greedy
  return some (least, most?, greed)
where
  braces? : Reader (Option (Nat × Option Nat)) := do
    let before ← get
    skip
    let number? : Reader (Option Nat) := do return (← takeWhile fun c => c.isDigit || c == ' ').trimAscii.toNat?
    let least? ← number?
    let hasComma ← accept ","
    let most? ← if hasComma then number? else pure least?
    if (least?.isSome || most?.isSome) && (← accept "}") then return some (least?.getD 0, most?)
    set before
    return none

/-- Reads the group that a reference such as `\g{-1}` is for. -/
private def groupName (name : String) : Reader GroupName := do
  if name.startsWith "-" then return .number ((← get).groups + 1 - ((name.drop 1).toNat?.getD 0))
  return match name.toNat? with
    | some number => .number number
    | none => .name name

mutual

private partial def alternatives : Reader Node := do
  let first ← sequence .empty
  if ← accept "|" then return .either first (← alternatives)
  return first

/-- Reads alternatives that number their groups alike. -/
private partial def branches : Reader Node := do
  let start := (← get).groups
  let first ← sequence .empty
  let { groups, .. } ← get
  unless ← accept "|" do return first
  modify ({ · with groups := start })
  let others ← branches
  modify fun state => { state with groups := max groups state.groups }
  return .either first others

private partial def sequence (before : Node) : Reader Node := do
  skipSpace
  match ← peek? with
  | none | some '|' | some ')' => return before
  | some c =>
    skip
    let node ← atom c
    let node ← match ← quantifier? with
      | some (least, most?, greed) => pure (.repetition node least most? greed)
      | none => pure node
    if (← quantifier?).isSome then throw "Nested quantifiers in regex"
    sequence (match before with | .empty => node | _ => .sequence before node)

private partial def atom (c : Char) : Reader Node := do
  let { flags, .. } ← get
  let character (set : CharSet) : Node := .character { set, ignoresCase := flags.ignoresCase }
  match c with
  | '.' => return .character { set := if flags.dotIsAny then {} else one '\n', isNegated := true }
  | '^' => return .assertion (if flags.isMultiline then .lineStart else .textStart)
  | '$' => return .assertion (if flags.isMultiline then .lineEnd else .lastLineEnd)
  | '[' => return .character (← bracket)
  | '(' => group
  | '*' | '+' | '?' => throw "Quantifier follows nothing in regex"
  | '\\' =>
    let some c ← peek? | throw "Trailing \\ in regex"
    skip
    match c with
    | 'A' => return .assertion .textStart
    | 'z' => return .assertion .textEnd
    | 'Z' => return .assertion .lastLineEnd
    | 'b' => return .assertion .wordBoundary
    | 'B' => return .assertion .noWordBoundary
    | 'G' => return .empty
    | 'K' => return .keep
    | 'N' =>
      if ← accept "{U+" then return character (one (← characterOf (numberOf (← takeTo '}') 16)))
      return .character { set := one '\n', isNegated := true }
    | 'R' =>
      let lineEnd := Node.sequence (.character { set := one '\r' }) (.character { set := one '\n' })
      return .atomic (.either lineEnd (.character { set := verticalSpace }))
    | 'X' =>
      let marks := Node.repetition (.character { set := Unicode.marks.get }) 0 none .greedy
      return .atomic (.sequence (.character { set := {}, isNegated := true }) marks)
    | 'g' =>
      let name ← if ← accept "{" then takeTo '}' else takeWhile fun c => c.isDigit || c == '-'
      return .reference (← groupName name.trimAscii.copy) flags.ignoresCase
    | 'k' =>
      let some opener ← peek? | throw "Sequence \\k... not terminated in regex"
      skip
      let name ← takeTo (if opener == '{' then '}' else if opener == '<' then '>' else opener)
      return .reference (.name name.trimAscii.copy) flags.ignoresCase
    | _ =>
      if c.isDigit && c != '0' then
        let more ← takeWhile Char.isDigit
        return .reference (.number ((String.ofList (c :: more.toList)).toNat?.getD 0)) flags.ignoresCase
      match ← escape c with
      | .character c => return character (one c)
      | .set set => return character set
  | _ => return character (one c)

/-- Reads a group after its opening parenthesis. -/
private partial def group : Reader Node := do
  let outside := (← get).flags
  let finish (node : Node) : Reader Node := do
    unless ← accept ")" do throw "Unmatched ( in regex"
    modify ({ · with flags := outside })
    return node
  let capture (name? : Option String) : Reader Node := do
    let number := (← get).groups + 1
    modify fun state => { state with
      groups := number, names := name?.elim state.names fun name => state.names ++ [(name, number)] }
    finish (.group number (← alternatives))
  unless ← accept "?" do return ← capture none
  if ← accept ":" then return ← finish (← alternatives)
  if ← accept "=" then return ← finish (.look true false (← alternatives))
  if ← accept "!" then return ← finish (.look true true (← alternatives))
  if ← accept "<=" then return ← finish (.look false false (← alternatives))
  if ← accept "<!" then return ← finish (.look false true (← alternatives))
  if ← accept ">" then return ← finish (.atomic (← alternatives))
  if ← accept "|" then return ← finish (← branches)
  if ← accept "P<" then return ← capture (← takeTo '>')
  if ← accept "<" then return ← capture (← takeTo '>')
  if ← accept "'" then return ← capture (← takeTo '\'')
  if ← accept "(" then
    let name := (← takeTo ')').trimAscii.copy.toList.filter fun c => !"<>'".contains c
    let name ← groupName (.ofList name)
    match ← alternatives with
    | .either yes no => return ← finish (.condition name yes no)
    | yes => return ← finish (.condition name yes .empty)
  let isReset ← accept "^"
  let on ← takeWhile Char.isAlpha
  let off ← if ← accept "-" then takeWhile Char.isAlpha else pure ""
  let start : Flags := if isReset then {} else outside
  let set (flag : Char) (before : Bool) : Bool := (before || on.contains flag) && !off.contains flag
  let flags : Flags := {
    ignoresCase := set 'i' start.ignoresCase
    isMultiline := set 'm' start.isMultiline
    dotIsAny := set 's' start.dotIsAny
    isSpaced := set 'x' start.isSpaced }
  if ← accept ":" then
    modify ({ · with flags })
    return ← finish (← alternatives)
  unless ← accept ")" do throw s!"Sequence (?{on}...) not recognized in regex"
  modify ({ · with flags })
  return .empty

end

/-! ## Compiling -/

inductive Instruction
  | character (class_ : Class)
  /-- Repeats a single character, and goes on with the next instruction. -/
  | characters (class_ : Class) (least : Nat) (most? : Option Nat) (greed : Greed)
  /-- Goes on in one place, and in the other one if that fails. -/
  | split (first second : Nat)
  | jump (target : Nat)
  | save (slot : Nat)
  /-- Forgets what the groups with these numbers have matched. -/
  | forget (first last : Nat)
  /-- Goes on elsewhere if nothing was matched since the position in a slot was saved. -/
  | leaveIfEmpty (slot target : Nat)
  | assertion (assertion : Assertion)
  | reference (group : Nat) (ignoresCase : Bool)
  /-- The part up to an `accept`, before the target, is matched on its own. -/
  | look (isAhead isNegated : Bool) (target : Nat)
  | atomic (target : Nat)
  /-- Goes on elsewhere if a group has not matched. -/
  | unless (group target : Nat)
  | accept
deriving Inhabited

structure Program where
  instructions : Array Instruction := #[]
  groups : Nat := 0
  /-- The slots for the starts and ends of groups, and for the starts of repetitions. -/
  slots : Nat := 2
  names : List (String × Nat) := []
  /-- Whether anything depends on what the groups have matched. -/
  hasReferences : Bool := false

private abbrev Compiler := StateT Program (Except String)

private def emit (instruction : Instruction) : Compiler Unit := do
  if (← get).instructions.size > 100000 then throw "Regexp too big"
  modify fun program => { program with instructions := program.instructions.push instruction }

private def here : Compiler Nat := return (← get).instructions.size

private def patch (place : Nat) (instruction : Instruction) : Compiler Unit :=
  modify fun program => { program with instructions := program.instructions.set! place instruction }

private def find (group : GroupName) : Compiler Nat := do
  match group with
  | .number number => if number == 0 || number > (← get).groups then throw "Reference to nonexistent group in regex" else return number
  | .name name =>
    let some number := (← get).names.lookup name | throw "Reference to nonexistent named group in regex"
    return number

/-- Whether something can match without taking a character. -/
private def Node.canBeEmpty : Node → Bool
  | .character .. => false
  | .sequence a b => a.canBeEmpty && b.canBeEmpty
  | .either a b => a.canBeEmpty || b.canBeEmpty
  | .group _ inner | .atomic inner => inner.canBeEmpty
  | .repetition inner least _ _ => least == 0 || inner.canBeEmpty
  | _ => true

/-- The lowest and the highest number of the groups in something. -/
private def Node.groups? : Node → Option (Nat × Nat)
  | .group number inner => join (some (number, number)) inner.groups?
  | .sequence a b | .either a b | .condition _ a b => join a.groups? b.groups?
  | .repetition inner .. | .look _ _ inner | .atomic inner => inner.groups?
  | _ => none
where
  join : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
    | some (a, b), some (c, d) => some (min a c, max b d)
    | a?, b? => a? <|> b?

private partial def compile (node : Node) : Compiler Unit := do
  match node with
  | .empty => return
  | .character class_ => emit (.character class_)
  | .sequence a b => compile a; compile b
  | .either a b =>
    let start ← here
    emit .accept
    compile a
    let stop ← here
    emit .accept
    patch start (.split (start + 1) (← here))
    compile b
    patch stop (.jump (← here))
  | .group number inner =>
    emit (.save (2 * number))
    compile inner
    emit (.save (2 * number + 1))
  | .repetition (.character class_) least most? greed => emit (.characters class_ least most? greed)
  | .repetition inner least most? .possessive => compile (.atomic (.repetition inner least most? .greedy))
  | .repetition inner least most? greed =>
    for _ in [0:least] do compileAgain inner
    match most? with
    | none => loop inner greed
    | some most =>
      let mut splits := #[]
      for _ in [least:most] do
        splits := splits.push (← here)
        emit .accept
        compileAgain inner
      let stop ← here
      for start in splits do patch start (split greed (start + 1) stop)
  | .assertion assertion => emit (.assertion assertion)
  | .reference group ignoresCase => emit (.reference (← find group) ignoresCase)
  | .look isAhead isNegated inner => separate inner (.look isAhead isNegated ·)
  | .atomic inner => separate inner .atomic
  | .keep => emit (.save 0)
  | .condition group yes no =>
    let group ← find group
    let start ← here
    emit .accept
    compile yes
    let stop ← here
    emit .accept
    patch start (.unless group (← here))
    compile no
    patch stop (.jump (← here))
where
  /-- Every repetition starts without the groups of the one before. -/
  compileAgain (inner : Node) : Compiler Unit := do
    if let some (first, last) := inner.groups? then emit (.forget first last)
    compile inner
  split (greed : Greed) (inside after : Nat) : Instruction :=
    if greed == .lazy then .split after inside else .split inside after
  loop (inner : Node) (greed : Greed) : Compiler Unit := do
    let start ← here
    emit .accept
    if inner.canBeEmpty then
      let slot := (← get).slots
      modify ({ · with slots := slot + 1 })
      emit (.save slot)
      compileAgain inner
      let stop ← here
      emit (.leaveIfEmpty slot (stop + 2))
    else compileAgain inner
    emit (.jump start)
    patch start (split greed (start + 1) (← here))
  separate (inner : Node) (instruction : Nat → Instruction) : Compiler Unit := do
    let start ← here
    emit .accept
    compile inner
    emit .accept
    patch start (instruction (← here))

/-! ## Matching -/

/-- Positions in the text by slot. Slots 2 n and 2 n + 1 are for group n, which is the whole match for n = 0. -/
abbrev Slots := Array (Option Nat)

/-- A choice that the machine can go back to. -/
private inductive Choice
  | place (counter position : Nat) (slots : Slots)
  /-- The positions from `low` up to `high`, starting with the highest one. -/
  | down (counter low high : Nat) (slots : Slots)
  /-- The positions from `low` up to `high`, starting with the lowest one. -/
  | up (counter low high : Nat) (slots : Slots)

private def holds (assertion : Assertion) (text : Array Char) (position : Nat) : Bool :=
  let isWord (k : Nat) : Bool := text[k]?.any wordCharacters.get.contains
  let isBoundary := (position > 0 && isWord (position - 1)) != isWord position
  match assertion with
  | .textStart => position == 0
  | .textEnd => position == text.size
  | .lastLineEnd => position == text.size || position + 1 == text.size && text[position]? == some '\n'
  | .lineStart => position == 0 || text[position - 1]? == some '\n'
  | .lineEnd => position == text.size || text[position]? == some '\n'
  | .wordBoundary => isBoundary
  | .noWordBoundary => !isBoundary

/-- What a run must fulfil at its end. -/
private inductive Goal
  | any
  /-- The match may not be empty at this position. -/
  | not (position : Nat)
  | only (position : Nat)

/-- What the machine keeps when it goes back. -/
private structure Progress where
  /-- How many steps are left. When none is left, the expression is given up. -/
  steps : Nat
  /-- The choices that were already met, by instruction and position. Meeting them again would only fail again. -/
  met : Std.HashSet Nat := {}

private abbrev Machine := StateT Progress (Except String)

/-- How many steps the machine may take for one text, unless a caller sets another limit, and after how many of them it starts to
remember choices. -/
private def stepLimit : Nat := 5000000
private def stepsWithoutMemory : Nat := 5000

/-- Whether a choice is a new one. It is not if the machine was in the same place before, and the repetitions around it had
started in the same places. That what the groups have matched is different only matters if there are references to them. -/
private def isNew (program : Program) (text : Array Char) (counter position : Nat) (slots : Slots) : Machine Bool := do
  let { steps, met } ← get
  if program.hasReferences || steps + stepsWithoutMemory > stepLimit then return true
  let place := slots.foldl (init := counter * (text.size + 1) + position) (start := 2 * program.groups + 2) fun place slot? =>
    place * (text.size + 2) + slot?.elim 0 (· + 1)
  if met.contains place then return false
  modify fun progress => { progress with met := progress.met.insert place }
  return true

private partial def run (program : Program) (text : Array Char) (goal : Goal) (counter position : Nat)
    (slots : Slots) (choices : Array Choice := #[]) : Machine (Option (Nat × Slots)) := do
  let { steps, .. } ← get
  if steps == 0 then throw "Complex regular subexpression recursion limit exceeded"
  modify ({ · with steps := steps - 1 })
  let goOn (counter position : Nat) (slots : Slots) (choices : Array Choice) := run program text goal counter position slots choices
  let goBack : Machine (Option (Nat × Slots)) :=
    match choices.back? with
    | none => return none
    | some (.place counter position slots) => goOn counter position slots choices.pop
    | some (.down counter low high slots) =>
      goOn counter high slots (if low < high then choices.pop.push (.down counter low (high - 1) slots) else choices.pop)
    | some (.up counter low high slots) =>
      goOn counter low slots (if low < high then choices.pop.push (.up counter (low + 1) high slots) else choices.pop)
  match program.instructions[counter]! with
  | .character class_ =>
    if text[position]?.any class_.contains then goOn (counter + 1) (position + 1) slots choices else goBack
  | .characters class_ least most? greed =>
    let limit := most?.elim text.size fun most => min text.size (position + most)
    let rec stop (k : Nat) : Nat := if k < limit && class_.contains text[k]! then stop (k + 1) else k
    let high := stop position
    let low := position + least
    if high < low || !(← isNew program text counter position slots) then goBack else
    match greed with
    | .possessive => goOn (counter + 1) high slots choices
    | .greedy => goOn (counter + 1) high slots (if low < high then choices.push (.down (counter + 1) low (high - 1) slots) else choices)
    | .lazy => goOn (counter + 1) low slots (if low < high then choices.push (.up (counter + 1) (low + 1) high slots) else choices)
  | .split first second =>
    if ← isNew program text counter position slots then
      goOn first position slots (choices.push (.place second position slots))
    else goBack
  | .jump target => goOn target position slots choices
  | .save slot => goOn (counter + 1) position (slots.set! slot (some position)) choices
  | .forget first last =>
    let slots := (last + 1 - first).fold (init := slots) fun k _ slots =>
      (slots.set! (2 * (first + k)) none).set! (2 * (first + k) + 1) none
    goOn (counter + 1) position slots choices
  | .leaveIfEmpty slot target => goOn (if slots[slot]! == some position then target else counter + 1) position slots choices
  | .assertion assertion => if holds assertion text position then goOn (counter + 1) position slots choices else goBack
  | .reference group ignoresCase =>
    let (some start, some stop) := (slots[2 * group]!, slots[2 * group + 1]!) | goBack
    let normalize (part : Array Char) : String :=
      let part := String.ofList part.toList
      if ignoresCase then Unicode.lowerCase part else part
    let length := stop - start
    if position + length <= text.size
        && normalize (text.extract start stop) == normalize (text.extract position (position + length)) then
      goOn (counter + 1) (position + length) slots choices
    else goBack
  | .look isAhead isNegated target =>
    let result? ← if isAhead then runApart .any (counter + 1) position slots else lookBehind (counter + 1) position slots
    match result?, isNegated with
    | some (_, slots), false => goOn target position slots choices
    | none, true => goOn target position slots choices
    | _, _ => goBack
  | .atomic target =>
    match ← runApart .any (counter + 1) position slots with
    | some (position, slots) => goOn target position slots choices
    | none => goBack
  | .unless group target =>
    goOn (if slots[2 * group + 1]!.isSome then counter + 1 else target) position slots choices
  | .accept =>
    let isGoal := match goal with
      | .any => true
      | .not forbidden => position != forbidden
      | .only wanted => position == wanted
    if isGoal then return some (position, slots) else goBack
where
  /-- Matches a part of the expression whose choices are nobody else's. -/
  runApart (goal : Goal) (counter position : Nat) (slots : Slots) : Machine (Option (Nat × Slots)) := do
    let { met, .. } ← get
    modify ({ · with met := {} })
    let result? ← run program text goal counter position slots
    modify ({ · with met })
    return result?
  /-- Tries everything before a position that ends there, the shortest first. -/
  lookBehind (counter position : Nat) (slots : Slots) : Machine (Option (Nat × Slots)) := do
    for length in [0:position + 1] do
      if let some result ← runApart (.only position) counter (position - length) slots then return some result
    return none

/-- The first match at or after a position. A match may not be empty at `forbidden?`. -/
private partial def search (program : Program) (text : Array Char) (start : Nat) (forbidden? : Option Nat := none) :
    Machine (Option Slots) := do
  if start > text.size then return none
  let goal := forbidden?.elim .any .not
  match ← run program text goal 0 start (.replicate program.slots none) with
  | some (stop, slots) => return some ((slots.set! 0 (slots[0]! <|> some start)).set! 1 (some stop))
  | none =>
    if program.instructions[0]? matches some (Instruction.assertion .textStart) then return none
    search program text (start + 1) forbidden?

end Regex

/-- An expression that is ready to be used. -/
structure Regex where
  program : Regex.Program

/-- What an expression has matched. -/
structure Match where
  text : Array Char
  slots : Regex.Slots

namespace Match

def start (found : Match) : Nat := (found.slots[0]?.join).getD 0
def stop (found : Match) : Nat := (found.slots[1]?.join).getD 0

/-- The text of a group, or nothing if it has not matched. Group 0 is the whole match. -/
def group (found : Match) (number : Nat) : String :=
  match found.slots[2 * number]?.join, found.slots[2 * number + 1]?.join with
  | some start, some stop => .ofList (found.text.extract start stop).toList
  | _, _ => ""

end Match

namespace Regex

/-- Reads an expression, or says what is wrong with it. -/
def parse (pattern : String) (ignoresCase : Bool := false) : Except String Regex := do
  let (node, state) ← alternatives.run { rest := pattern.toList, flags := { ignoresCase } }
  unless state.rest.isEmpty do throw "Unmatched ) in regex"
  let start : Program := { groups := state.groups, slots := 2 * state.groups + 2, names := state.names }
  let ((), program) ← (compile node).run start
  let hasReferences := program.instructions.any fun
    | .reference .. | .unless .. => true
    | _ => false
  return { program := { program with instructions := program.instructions.push .accept, hasReferences } }

/-- The first match in a text. -/
def first? (regex : Regex) (text : String) (steps : Nat := stepLimit) : Except String (Option Match) := do
  let text := text.toList.toArray
  let (slots?, _) ← (search regex.program text 0).run { steps }
  return slots?.map ({ text, slots := · })

/-- All matches in a text, from left to right. -/
partial def all (regex : Regex) (text : String) (steps : Nat := stepLimit) : Except String (Array Match) := do
  let text := text.toList.toArray
  let (found, _) ← (go text 0 none #[]).run { steps }
  return found
where
  go (text : Array Char) (start : Nat) (forbidden? : Option Nat) (found : Array Match) : Machine (Array Match) := do
    modify ({ · with met := {} })
    let some slots ← search regex.program text start forbidden? | return found
    let next : Match := { text, slots }
    go text next.stop (if next.start == next.stop then some next.stop else none) (found.push next)

/-- Replaces all matches in a text. -/
def replace {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] (regex : Regex) (text : String)
    (by_ : Match → m String) (steps : Nat := stepLimit) : m String := do
  let found ← regex.all text steps
  if found.isEmpty then return text
  let characters := text.toList.toArray
  let piece (start stop : Nat) : String := .ofList (characters.extract start stop).toList
  let (result, stop) ← found.foldlM (init := ("", 0)) fun (result, last) next =>
    return (result ++ piece last next.start ++ (← by_ next), next.stop)
  return result ++ piece stop characters.size

/-- Removes all matches from a text. The text stays as it is if that takes too long. -/
def remove (regex : Regex) (text : String) : String :=
  let result : Except String String := regex.replace text fun _ => return ""
  result.toOption.getD text

end Regex

end Biber

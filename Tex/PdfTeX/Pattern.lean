/-!
# Patterns for `\pdfmatch`

They are the extended regular expressions of POSIX, with what the C library of GNU adds to them.
-/

namespace Tex.PdfTex

/-- A regular expression. -/
inductive Pattern where
  | empty
  | byte (matches_ : UInt8 → Bool)
  /-- A place between two bytes, given by whether the text has one before it and one after it. -/
  | place (matches_ : Option UInt8 → Option UInt8 → Bool)
  | sequence (first second : Pattern)
  | either (first second : Pattern)
  | group (number : Nat) (inner : Pattern)
  /-- What the group with this number matched. -/
  | again (number : Nat)
  | repeated (least : Nat) (most : Option Nat) (inner : Pattern)
instance : Inhabited Pattern := ⟨.empty⟩

/-- Where the whole pattern and each of its groups matched: the first position, and the one after the last. -/
abbrev Match := Array (Option (Nat × Nat))

namespace Pattern

/-! ## Reading a pattern -/

private def isWord (c : UInt8) : Bool := (Char.ofNat c.toNat).isAlphanum || c == '_'.toUInt8

private def classes : List (String × (Char → Bool)) :=
  [("alpha", Char.isAlpha), ("digit", Char.isDigit), ("alnum", Char.isAlphanum), ("upper", Char.isUpper),
    ("lower", Char.isLower), ("space", fun c => c == ' ' || c.toNat >= 9 && c.toNat <= 13),
    ("blank", fun c => c == ' ' || c == '\t'), ("cntrl", fun c => c.toNat < 32 || c.toNat == 127),
    ("print", fun c => c.toNat >= 32 && c.toNat < 127), ("graph", fun c => c.toNat > 32 && c.toNat < 127),
    ("punct", fun c => c.toNat > 32 && c.toNat < 127 && !c.isAlphanum),
    ("xdigit", fun c => c.isDigit || c.toLower >= 'a' && c.toLower <= 'f')]

/-- What is left of the pattern, and the number of the next group. -/
private abbrev Parser := EStateM String (List Char × Nat)

private def peek : Parser (Option Char) := return (← get).1.head?
private def skip (count : Nat := 1) : Parser Unit := modify fun (rest, groups) => (rest.drop count, groups)

/-- Takes `text` if it comes next. -/
private def accept (text : String) : Parser Bool := do
  if !text.toList.isPrefixOf (← get).1 then return false
  skip text.length
  return true

/-- Reads the name of a character or a class in brackets, up to `stop`. -/
private partial def bracketName (stop : String) (name : String := "") : Parser String := do
  if ← accept stop then return name
  let some c ← peek | throw "Unmatched [, [^, [:, [., or [="
  skip
  bracketName stop (name.push c)

/-- Reads one end of a range in brackets. -/
private def bracketCharacter : Parser Char := do
  for (start, stop) in [("[.", ".]"), ("[=", "=]")] do
    if ← accept start then
      let [c] := (← bracketName stop).toList | throw "Invalid collation character"
      return c
  let some c ← peek | throw "Unmatched [, [^, [:, [., or [="
  skip
  return c

/-- Reads the rest of a list in brackets; `known` tests for what it has so far. -/
private partial def brackets (known : Char → Bool) (isFirst : Bool) : Parser (Char → Bool) := do
  if !isFirst then
    if ← accept "]" then return known
  if ← accept "[:" then
    let some (_, inClass) := classes.find? (·.1 == (← bracketName ":]")) | throw "Invalid character class name"
    brackets (fun c => known c || inClass c) false
  else
    let first ← bracketCharacter
    let isRange := match (← get).1 with
      | '-' :: next :: _ => next != ']'
      | _ => false
    if !isRange then return ← brackets (fun c => known c || c == first) false
    skip
    let last ← bracketCharacter
    if last < first then throw "Invalid range end"
    brackets (fun c => known c || c >= first && c <= last) false

/-- Reads a number, if one comes next. -/
private def number? : Parser (Option Nat) := do
  let digits := (← get).1.takeWhile Char.isDigit
  skip digits.length
  return (String.ofList digits).toNat?

/-- Reads the numbers after a left brace. -/
private def bounds : Parser (Nat × Option Nat) := do
  let least? ← number?
  let hasComma ← accept ","
  let most? ← if hasComma then number? else pure least?
  if !(← accept "}") then throw (if (← peek).isSome then "Invalid content of \\{\\}" else "Unmatched \\{")
  if !hasComma && least?.isNone || most?.any (· < least?.getD 0) then throw "Invalid content of \\{\\}"
  return (least?.getD 0, most?)

private def wordEdge (before after : Bool) : Pattern :=
  .place fun left right => left.any isWord == before && right.any isWord == after

/-- What a backslash and the character after it stand for. -/
private def escaped (c : Char) : Parser Pattern := do
  match c with
  | 'w' => return .byte isWord
  | 'W' => return .byte (!isWord ·)
  | 's' => return .byte fun c => c == 32 || c >= 9 && c <= 13
  | 'S' => return .byte fun c => !(c == 32 || c >= 9 && c <= 13)
  | '<' => return wordEdge false true
  | '>' => return wordEdge true false
  | 'b' => return .place fun left right => left.any isWord != right.any isWord
  | 'B' => return .place fun left right => left.any isWord == right.any isWord
  | '`' => return .place fun left _ => left.isNone
  | '\'' => return .place fun _ right => right.isNone
  | _ =>
    if c >= '1' && c <= '9' then
      if c.toNat - 48 >= (← get).2 then throw "Invalid back reference"
      return .again (c.toNat - 48)
    return .byte (· == c.toNat.toUInt8)

mutual

/-- Reads alternatives, up to a right parenthesis if `isGroup`. -/
private partial def alternatives (isGroup : Bool) : Parser Pattern := do
  let first ← branch isGroup .empty true
  if ← accept "|" then return .either first (← alternatives isGroup) else return first

/-- Reads the rest of a sequence that starts with `before`. -/
private partial def branch (isGroup : Bool) (before : Pattern) (isFirst : Bool) : Parser Pattern := do
  let some c ← peek | return before
  if c == '|' || c == ')' && isGroup then return before
  if isFirst && (c == '*' || c == '+' || c == '?' || c == '{') then throw "Invalid preceding regular expression"
  branch isGroup (.sequence before (← repetitions (← atom))) false

private partial def repetitions (inner : Pattern) : Parser Pattern := do
  if ← accept "*" then repetitions (.repeated 0 none inner)
  else if ← accept "+" then repetitions (.repeated 1 none inner)
  else if ← accept "?" then repetitions (.repeated 0 (some 1) inner)
  else if ← accept "{" then
    let (least, most?) ← bounds
    repetitions (.repeated least most? inner)
  else return inner

private partial def atom : Parser Pattern := do
  let some c ← peek | return .empty
  skip
  match c with
  | '.' => return .byte fun _ => true
  | '^' => return .place fun left _ => left.isNone
  | '$' => return .place fun _ right => right.isNone
  | '[' =>
    let isNegated ← accept "^"
    let inList ← brackets (fun _ => false) true
    return .byte fun c => inList (Char.ofNat c.toNat) != isNegated
  | '(' =>
    let (rest, number) ← get
    set (rest, number + 1)
    let inner ← alternatives true
    if !(← accept ")") then throw "Unmatched ( or \\("
    return .group number inner
  | '\\' =>
    let some c ← peek | throw "Trailing backslash"
    skip
    escaped c
  | _ => return .byte (· == c.toNat.toUInt8)

end

/-- What a pattern has to be to match the lower case of what it matches when case does not matter. -/
private def lowerCase : List Char → List Char
  | '\\' :: c :: rest => '\\' :: c :: lowerCase rest
  | c :: rest => c.toLower :: lowerCase rest
  | [] => []

/-- Reads a pattern, and also returns how many groups it has, or says what is wrong with it. If `isLower`, the texts to
match will be the lower case of those that are meant. -/
def parse (pattern : ByteArray) (isLower : Bool := false) : Except String (Pattern × Nat) :=
  let pattern := pattern.toList.map fun byte => Char.ofNat byte.toNat
  let pattern := if isLower then ((String.ofList (lowerCase pattern)).replace "[:upper:]" "[:alpha:]").toList else pattern
  match (alternatives false).run (pattern, 1) with
  | .ok pattern (_, next) => .ok (pattern, next - 1)
  | .error message _ => .error message

/-! ## Matching -/

/-- Goes through the ways in which a pattern can match at `i`, and returns the longest match of the whole that `goOn`
finds after one of them. Of several that are equally long, the first one counts. -/
private partial def search (text : ByteArray) (pattern : Pattern) (i : Nat) (found : Match)
    (goOn : Nat → Match → Option Match) : Option Match :=
  match pattern with
  | .empty => goOn i found
  | .byte matches_ => if (text[i]?).any matches_ then goOn (i + 1) found else none
  | .place matches_ => if matches_ (if i == 0 then none else text[i - 1]?) text[i]? then goOn i found else none
  | .sequence first second => search text first i found fun i found => search text second i found goOn
  | .either first second => longer (search text first i found goOn) fun _ => search text second i found goOn
  | .group number inner => search text inner i found fun stop found => goOn stop (found.set! number (some (i, stop)))
  | .again number => do
    let (start, stop) ← found[number]!
    guard (text.extract start stop == text.extract i (i + stop - start) && i + stop - start <= text.size)
    goOn (i + stop - start) found
  | .repeated least most? inner => many least most? inner 0 i found
where
  longer (first : Option Match) (second : Unit → Option Match) : Option Match :=
    let stop (found : Option Match) : Option Nat := do return (← (← found)[0]!).2
    if stop first == some text.size then first
    else
      let second := second ()
      if first.isNone || (stop second).any fun stop2 => (stop first).any (· < stop2) then second else first
  /-- Goes on after `count` repetitions. -/
  many (least : Nat) (most? : Option Nat) (inner : Pattern) (count i : Nat) (found : Match) : Option Match :=
    let more := if most?.any (· <= count) then none else
      search text inner i found fun stop found =>
        if stop == i && count >= least then none else many least most? inner (count + 1) stop found
    longer more fun _ => if count >= least then goOn i found else none

/-- Finds the first place where a pattern with so many groups matches, and the longest match there. -/
def find? (pattern : Pattern) (groups : Nat) (text : ByteArray) : Option Match :=
  (List.range (text.size + 1)).findSome? fun start =>
    search text pattern start (.replicate (groups + 1) none) fun stop found => some (found.set! 0 (some (start, stop)))

end Pattern

end Tex.PdfTex

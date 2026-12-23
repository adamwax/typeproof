import Std.Internal.Parsec.String

/-!
# What a program in Perl says

This reads as much of Perl as people write into the settings of `latexmk`. It never gives up: what it does not know is read as a
row of signs and names, and the statements around that are still there.
-/

namespace Latex.Perl

open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Node where
  /-- A name, a number, or an operator such as `eq`. -/
  | word (text : String)
  /-- A variable with its sign, such as `$pdf_mode`, or a function with one, such as `&std_tex_cmds`. -/
  | variable (name : String)
  | text (content : String)
  /-- A text with the values of some expressions in it. -/
  | joined (parts : List (List Node))
  /-- A regular expression, with the letters after it. -/
  | pattern (expression flags : String)
  /-- What `s/a/b/` does to a text. -/
  | change (expression replacement flags : String)
  /-- Something else that has a value, such as what a program prints. -/
  | other
  | sign (text : String)
  /-- What is in parentheses. -/
  | list (nodes : List Node)
  /-- What is in brackets. -/
  | index (nodes : List Node)
  /-- What is in braces, be it statements or the key of a hash. A statement comes with the line that it starts in. -/
  | block (statements : List (Nat × List Node))
deriving Inhabited

/-- A statement, with the line that it starts in. -/
abbrev Statement := Nat × List Node

private def closing : Char → Char
  | '(' => ')' | '[' => ']' | '{' => '}' | '<' => '>' | mark => mark

/-- Reads up to the mark that closes a text, and past it. Brackets can be in each other. -/
private partial def upTo (opening : Char) (depth : Nat := 0) (before : String := "") : Parser String := do
  let some c ← peek? | return before
  skip
  if c == '\\' then upTo opening depth (before ++ s!"\\{← any <|> pure '\\'}")
  else if c == closing opening then if depth = 0 then return before else upTo opening (depth - 1) (before.push c)
  else upTo opening (if c == opening then depth + 1 else depth) (before.push c)

private def isLetter (c : Char) : Bool := c.isAlpha || c == '_'

private def isInName (c : Char) : Bool := isLetter c || c.isDigit

/-- A name, which can be in a module, such as `File::copy`. That of the program itself is left out, as in `$::x` and `$main::x`. -/
private def name : Parser String := do
  let part := attempt do return (← satisfy isLetter).toString ++ (← manyChars (satisfy isInName))
  let first ← attempt (skipString "::" *> part) <|> part
  let parts := first :: (← many (attempt (skipString "::" *> part))).toList
  return "::".intercalate (if 1 < parts.length then parts.dropWhile (· == "main") else parts)

/-- The name of a variable after its sign. Some variables are called by a sign, such as `$_` and `$^O`. -/
private def variableName : Parser String :=
  let special := attempt do return s!"^{← skipChar '^' *> satisfy Char.isUpper}"
  name <|> many1Chars digit <|> special
    <|> attempt (skipChar '{' *> ws *> (name <|> special) <* ws <* skipChar '}')
    <|> attempt (do return s!"${← skipChar '$' *> name}")
    <|> attempt (do return s!"#{← skipChar '#' *> name}")
    <|> (return (← satisfy fun c => "!@?&/\\,;.|\"".contains c).toString)

/-- A text in which a backslash only keeps a mark from closing it. -/
private def plain (mark : Char) (raw : String) : Node :=
  .text (String.ofList (go raw.toList))
where
  go : List Char → List Char
    | '\\' :: c :: rest => if c == '\\' || c == mark || c == closing mark then c :: go rest else '\\' :: go (c :: rest)
    | c :: rest => c :: go rest
    | [] => []
  termination_by text => text.length

/-- What a backslash and a character stand for in other texts. -/
private def escaped : Char → String
  | 'n' => "\n" | 't' => "\t" | 'r' => "\r" | '0' | 'a' | 'e' => "" | c => c.toString

/-- The words after which a statement goes on up to the end of a block. -/
private def blockWords : List String :=
  ["if", "elsif", "else", "unless", "while", "until", "for", "foreach", "sub", "BEGIN", "END"]

/-- The operators that are words, and other words that come before a value. -/
private def operatorWords : List String :=
  ["and", "or", "not", "xor", "eq", "ne", "lt", "gt", "le", "ge", "cmp", "x", "if", "unless", "while", "until", "for", "foreach",
    "return", "my", "our", "local", "defined", "exists", "delete", "scalar", "ref", "keys", "values", "each", "push", "unshift",
    "shift", "pop", "splice", "split", "join", "grep", "map", "sort", "reverse", "print", "die", "warn"]

/-- The letters after a regular expression. -/
private def flags : Parser String := manyChars (satisfy Char.isLower)

private def signs : List String :=
  ["<=>", "**=", "||=", "&&=", "//=", "...", "->", "++", "--", "**", "=~", "!~", "==", "!=", "<=", ">=", "&&", "||", "//", "..",
    "+=", "-=", ".=", "*=", "/=", "|=", "=>", "<<", ">>"]

/-- Whether an operator comes next, and not another value. -/
private def isValue : Node → Bool
  | .word word => !operatorWords.contains word
  | .sign _ => false
  | _ => true

/-- Reads blanks and comments. -/
private def blanks : Parser Unit :=
  discard <| many <| skip' (satisfy Char.isWhitespace) <|> skipChar '#' *> skip' (manyChars (satisfy (· != '\n')))
where
  skip' {α : Type} (parser : Parser α) : Parser Unit := discard parser

/-- Where the lines of a text end, in bytes. -/
private def endsOfLines (text : String) : Array Nat :=
  (text.foldl (init := (#[], 0)) fun (ends, place) c => (if c == '\n' then ends.push place else ends, place + c.utf8Size)).1

section

variable (ends : Array Nat)

/-- The number of the line that comes next. -/
private def line : Parser Nat := fun place =>
  .success place (go place.2.offset.byteIdx 0 ends.size)
where
  go (place low high : Nat) : Nat :=
    if low < high then
      let middle := (low + high) / 2
      if ends[middle]! < place then go place (middle + 1) high else go place low middle
    else low + 1
  termination_by high - low

mutual

/-- Reads a text in which variables stand for their values. -/
private partial def filled (raw : String) : Node :=
  let parts : Parser (Array (List Node)) := many (attempt variableInText <|> charactersInText)
  match parts.run raw with
  | .error _ => .text raw
  | .ok parts =>
    let close (parts : Array (List Node)) (text : String) := if text.isEmpty then parts else parts.push [.text text]
    let (parts, last) := parts.foldl (init := (#[], "")) fun (before, text) part =>
      if let [.text more] := part then (before, text ++ more) else ((close before text).push part, "")
    match (close parts last).toList with
    | [] => .text ""
    | [[.text all]] => .text all
    | parts => .joined parts

private partial def charactersInText : Parser (List Node) := do
  let plain ← manyChars (satisfy fun c => !"\\$@".contains c)
  if !plain.isEmpty then return [.text plain]
  let c ← any
  return [.text (← if c == '\\' then escaped <$> any <|> pure "\\" else pure c.toString)]

/-- A variable in a text, or an element of it. -/
private partial def variableInText : Parser (List Node) := do
  let sign ← satisfy fun c => c == '$' || c == '@'
  let name ← variableName
  let key := attempt do return Node.block [(0, [← skipChar '{' *> node none <* skipChar '}'])]
  let place := attempt do
    let digits ← skipChar '[' *> manyChars (satisfy fun c => c.isDigit || c == '-') <* skipChar ']'
    return Node.index [.word digits]
  return .variable s!"{sign}{name}" :: (← optional (key <|> place)).toList

/-- Reads a text, a list or a regular expression that starts with a word such as `qw`. -/
private partial def quoted (word : String) : Parser Node := attempt do
  unless ["q", "qq", "qw", "qx", "qr", "m", "s", "tr", "y"].contains word do fail "no text starts with this word"
  blanks
  let mark ← satisfy fun c => !isInName c && !",;=)}".contains c
  let content ← upTo mark
  match word with
  | "q" => return plain mark content
  | "qq" => return filled content
  | "qw" =>
    let words := (content.split Char.isWhitespace).toList.filter (!·.isEmpty)
    return .list ((words.map fun word => Node.text word.copy).intersperse (.sign ","))
  | "qx" => return .other
  | "m" => return .pattern content (← flags)
  | "qr" => return .text s!"(?{← flags}:{content})"
  | _ =>
    if closing mark != mark then blanks; discard any
    let replacement ← upTo mark
    let flags ← flags
    return if word == "s" then .change content replacement flags else .other

/-- Reads what comes next. What a sign means can depend on what is `before` it. -/
private partial def node (before : Option Node) : Parser Node := do
  let c ← any
  match c with
  | '\'' => return plain c (← upTo c)
  | '"' => return filled (← upTo c)
  | '`' => discard (upTo c); return .other
  | '(' => return .list (← inside ')')
  | '[' => return .index (← inside ']')
  | '{' => return .block (← statements (isInner := true))
  | '$' | '@' => return .variable s!"{c}{← variableName <|> pure ""}"
  | _ => pure ()
  if c.isDigit then
    let rest ← manyChars (satisfy isInName)
    let fraction := attempt do return s!".{← skipChar '.' *> many1Chars digit}"
    return .word s!"{c}{rest}{← fraction <|> pure ""}"
  if isLetter c then
    let word := s!"{c}{← manyChars (satisfy isInName)}"
    let rest ← many (attempt (skipString "::" *> name))
    if !rest.isEmpty then return .word ("::".intercalate (word :: rest.toList))
    if before matches some (.sign "-") | some (.sign "->") then return .word word
    return ← quoted word <|> pure (.word word)
  if !before.any isValue then
    if c == '%' || c == '&' then
      if let some name ← optional variableName then return .variable s!"{c}{name}"
    if c == '<' then
      if let some names ← optional (attempt (manyChars (satisfy fun c => !">\n;".contains c) <* skipChar '>')) then
        -- A pattern for the names of files stands for these names, and anything else for what comes from a file.
        return if names.any fun (c : Char) => ".*?".contains c then .list [.word "glob", .list [.text names]] else .other
    if c == '/' && !(← peek?).any (· == '/') then return .pattern (← upTo c) (← flags)
  let longer := (signs.filter (·.startsWith c)).map fun sign => Node.sign <$> (pstring (sign.drop 1).copy *> pure sign)
  longer.foldr (· <|> ·) (pure (.sign c.toString))

private partial def inside (closing : Char) (before : Array Node := #[]) : Parser (List Node) := do
  blanks
  let some c ← peek? | return before.toList
  if c == closing then skip; return before.toList
  inside closing (before.push (← node before.back?))

/-- Reads the rest of a statement. -/
private partial def statement (before : Array Node := #[]) : Parser (List Node) := do
  blanks
  match ← peek? with
  | none | some '}' => return before.toList
  | some ';' => skip; return before.toList
  | _ =>
    let next ← node before.back?
    let all := before.push next
    let endsHere := next matches .block _ && match (all[0]? : Option Node) with
      | some (.word word) => blockWords.contains word
      | some (.block _) => true
      | _ => false
    if endsHere then return all.toList else statement all

private partial def statements (isInner : Bool) (before : Array Statement := #[]) : Parser (List Statement) := do
  blanks
  let some c ← peek? | return before.toList
  if c == '}' then
    skip
    if isInner then return before.toList else statements isInner before
  else
    let line ← line ends
    let nodes ← statement
    statements isInner (if nodes.isEmpty then before else before.push (line, nodes))

end

end

/-- Empties the lines that are not part of the program: documentation, which starts with one such as `=head1`, a text after
`<<"END"`, and everything after `__END__`. -/
private def withoutTexts (source : String) : String :=
  let (lines, _) := (source.splitOn "\n").foldl (init := ((#[] : Array String), (none : Option (String → Bool))))
    fun (lines, isLast?) line =>
      let starts := (line.toList.take 2) matches ['=', _] && (line.drop 1).startsWith Char.isAlpha
      match isLast? with
      | some isLast => (lines.push "", if isLast line then none else isLast?)
      | none =>
        if line == "__END__" || line == "__DATA__" then (lines.push "", some fun _ => false)
        else if starts then (lines.push "", some (·.startsWith "=cut"))
        else (lines.push line, (mark? line).map fun mark line => line.trimAscii == mark)
  "\n".intercalate lines.toList
where
  /-- The mark that ends the text after this line, if there is one. -/
  mark? (line : String) : Option String := do
    let [before, rest] := line.splitOn "<<" | none
    guard !before.trimAsciiStart.startsWith "#"
    let rest := (rest.dropWhile (· == '~')).copy
    let mark := match rest.toList with
      | '"' :: _ | '\'' :: _ => ((rest.drop 1).takeWhile fun c => c != '"' && c != '\'').copy
      | first :: _ => if isLetter first then (rest.takeWhile isInName).copy else ""
      | [] => ""
    guard !mark.isEmpty
    return mark

/-- The most bytes in a program that is read, and how deep its brackets can be in each other. Of 650 that people have written for
`latexmk`, the largest has 61000, and none has more than 8 brackets in each other. -/
private def limits : Nat × Nat := (100000, 50)

/-- How deep the brackets of a text are in each other, wherever they are. -/
private def depth (text : String) : Nat :=
  (text.foldl (init := (0, 0)) fun (depth, most) c =>
    if "([{".contains c then (depth + 1, max most (depth + 1)) else if ")]}".contains c then (depth - 1, most) else (depth, most)).2

/-- The statements of a program, unless reading it could take too long. It can come from Windows, with a mark for its encoding and
other ends of lines. -/
def read (source : String) : Option (List Statement) := do
  guard (source.utf8ByteSize ≤ limits.1 && depth source ≤ limits.2)
  let source := withoutTexts <| ((source.dropPrefix "\uFEFF").copy).replace "\r\n" "\n"
  match (statements (endsOfLines source) (isInner := false)).run source with
  | .ok statements => some statements
  | .error _ => some []

end Latex.Perl

/-!
# Patterns for names of files

`\addbibresource[glob]{parts/*.bib}` stands for every file whose name fits. The patterns are those of Perl, which the manual of
`File::Glob` describes.
-/

namespace Biber.Glob

/-- The patterns in a text, with spaces between them. Quotation marks keep spaces. -/
private def words (text : String) : List (List Char) :=
  let finish (words : List (List Char)) (word? : Option (List Char)) : List (List Char) := word?.elim words fun word => word.reverse :: words
  let (words, word?, _) := text.foldl (init := (([] : List (List Char)), (none : Option (List Char)), (none : Option Char)))
    fun (words, word?, quote?) c =>
      if quote? == some c then (words, word?, none)
      else if quote?.isNone && (c == '"' || c == '\'') then (words, some (word?.getD []), some c)
      else if quote?.isNone && c.isWhitespace then (finish words word?, none, none)
      else (words, some (c :: word?.getD []), quote?)
  (finish words word?).reverse

/-- Splits what comes after an open brace at its commas. Returns the choices and what comes after the brace that closes it. -/
private def choices? (text : List Char) : Option (List (List Char) × List Char) :=
  go text [] [] 0
where
  go : List Char → List (List Char) → List Char → Nat → Option (List (List Char) × List Char)
    | [], _, _, _ => none
    | '}' :: rest, choices, choice, 0 => some ((choice.reverse :: choices).reverse, rest)
    | ',' :: rest, choices, choice, 0 => go rest (choice.reverse :: choices) [] 0
    | c :: rest, choices, choice, depth =>
      go rest choices (c :: choice) (if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)

/-- The most patterns that one can stand for. A few choices after each other would make millions. -/
private def mostPatterns : Nat := 1000

/-- The patterns that one with choices such as `{a,b}` stands for. -/
private def withoutChoices (pattern : List Char) : List (List Char) :=
  go [pattern] [] mostPatterns
where
  /-- Takes the choices out of the first of some patterns until there are none left. -/
  go : List (List Char) → List (List Char) → Nat → List (List Char)
    | [], done, _ | _, done, 0 => done.reverse
    | pattern :: others, done, steps + 1 =>
      let (before, rest) := pattern.span (· != '{')
      match if rest.isEmpty then none else choices? (rest.drop 1) with
      | some (choices, after) => go (choices.map (before ++ · ++ after) ++ others) done steps
      | none => go others (pattern :: done) steps

/-- Reads a set of characters such as `[a-z]` or `[!ab]` after its first bracket. Without a second one, it is no set. -/
private def set? (text : List Char) : Option ((Char → Bool) × List Char) := do
  let isNegated := text.head? == some '!'
  let first :: rest := if isNegated then text.tail else text | none
  let (inner, _ :: rest) := rest.span (· != ']') | none
  return (fun c => contains (first :: inner) c != isNegated, rest)
where
  contains : List Char → Char → Bool
    | first :: '-' :: last :: rest, c => first <= c && c <= last || contains rest c
    | one :: rest, c => one == c || contains rest c
    | [], _ => false

/-- What a name has to have in one place: any number of characters, one that fits, or this one. -/
private inductive Piece
  | many
  | one (fits : Char → Bool)
  | same (c : Char)

private partial def pieces : List Char → List Piece
  | [] => []
  | '*' :: rest => .many :: pieces rest
  | '?' :: rest => .one (fun _ => true) :: pieces rest
  | c :: rest =>
    match if c == '[' then set? rest else none with
    | some (fits, rest) => .one fits :: pieces rest
    | none => .same c :: pieces rest

/-- The bytes of a text, which count as characters here. -/
private def bytes (text : String) : List Char :=
  text.toUTF8.toList.map fun byte => .ofNat byte.toNat

/-- Whether the name of a file or folder fits. Hidden ones only do if the pattern has a dot at its start. -/
private def fitsName (pattern name : String) : Bool :=
  let characters := (bytes name).toArray
  let step (places : Array Nat) (fits : Char → Bool) : Array Nat :=
    (places.filter fun place => characters[place]?.any fits).map (· + 1)
  /- The places that the pattern can have got to. -/
  let places := (pieces (bytes pattern)).foldl (init := #[0]) fun places piece =>
    match piece with
    | .many => places[0]?.elim #[] fun first => (List.range' first (characters.size + 1 - first)).toArray
    | .one fits => step places fits
    | .same c => step places (· == c)
  places.contains characters.size && (!name.startsWith "." || pattern.startsWith ".")

private def fits (pattern path : String) : Bool :=
  let (patterns, names) := (pattern.splitOn "/", path.splitOn "/")
  patterns.length == names.length && (patterns.zip names).all fun (pattern, name) => fitsName pattern name

/-- Where a name comes among others: capital letters count as small ones, and what is not in ASCII comes first. -/
private def key (name : String) : List UInt8 :=
  (name.toLower.toUTF8.push 0).toList.map (· + 128)

/-- The files that a pattern stands for. A name without wild cards stands for itself, even if there is no such file. -/
def expand (pattern : String) (files : Array String) : List String :=
  (words pattern).flatMap fun word => (withoutChoices word).flatMap fun pattern =>
    if (pieces pattern).all (· matches .same _) then [.ofList pattern] else
    let pattern := String.ofList pattern
    let (folder, pattern) := (pattern.dropPrefix? "./").elim ("", pattern) (("./", ·.copy))
    let found := (files.filter (fits pattern)).qsort fun a b => key a < key b || key a == key b && a < b
    (found.map (folder ++ ·)).toList

end Biber.Glob

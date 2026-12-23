import Biber.Entry
import Biber.Decode
import Biber.Regex

/-!
# Names

How the names in a `.bib` file are split into parts is described in the manual of the Perl module Text::BibTeX::Name. What
Biber then does with the parts was found out by trying it.
-/

namespace Biber.Names

open Unicode (isSpace)

/-! ## Lists -/

/-- Splits a text at a word that stands between spaces outside braces. -/
partial def splitList (text : String) (separator : String := "and") : Array String :=
  let characters := text.toList.toArray
  let word := (" " ++ separator ++ " ").toList.toArray
  let slice (start stop : Nat) : String := .ofList (characters.extract start stop).toList
  let isWord (k : Nat) : Bool :=
    (List.range word.size).all fun j => characters[k + j]?.any (·.toLower == word[j]!)
  let rec go (k start depth : Nat) (items : Array String) : Array String :=
    if h : k < characters.size then
      match characters[k] with
      | '{' => go (k + 1) start (depth + 1) items
      | '}' => go (k + 1) start (depth - 1) items
      | ' ' =>
        /- The space after the word may also be the one before the next word. -/
        if depth == 0 && isWord k then go (k + word.size - 1) (k + word.size) 0 (items.push (slice start k))
        else go (k + 1) start depth items
      | _ => go (k + 1) start depth items
    else items.push (slice start characters.size)
  go 0 0 0 #[]

/-- Whether an item stands for all others. -/
def isOthers (item : String) : Bool :=
  let item := if item.startsWith "{" && item.endsWith "}" then ((item.drop 1).dropEnd 1).copy else item
  item.toLower == "others"

/-! ## Words and parts -/

/-- The words of a name, those before the first comma, before the second one, and so on. -/
private def words (name : String) : Array (Array String) :=
  let finish (groups : Array (Array String)) (word : String) : Array (Array String) :=
    if word.isEmpty then groups else groups.modify (groups.size - 1) (·.push word)
  let (groups, word, _) := name.foldl (init := (#[#[]], "", 0)) fun (groups, word, depth) c =>
    if c == '{' then (groups, word.push c, depth + 1)
    else if c == '}' then (groups, word.push c, depth - 1)
    else if depth == 0 && isSpace c then (finish groups word, "", depth)
    else if depth == 0 && c == ',' then ((finish groups word).push #[], "", depth)
    else (groups, word.push c, depth)
  finish groups word

/-- The words of a text that has no commas, or whose commas don't count. -/
def wordsOf (text : String) : Array String :=
  let (words, word, _) := text.foldl (init := (#[], "", 0)) fun (words, word, depth) c =>
    if depth == 0 && isSpace c then (if word.isEmpty then words else words.push word, "", depth)
    else (words, word.push c, if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)
  if word.isEmpty then words else words.push word

private def lowerCaseLetters : Thunk CharSet := Thunk.mk fun _ => (Unicode.property? "Ll").getD {}

private def startsLower (word : String) : Bool :=
  lowerCaseLetters.get.contains word.front

/-- The words of each part of a name. -/
structure Parts where
  given : Array String := #[]
  pre : Array String := #[]
  family : Array String := #[]
  suffix : Array String := #[]

/-- Splits a name with at most two commas. Words that start with a small letter are the prefix. -/
private def split (groups : Array (Array String)) : Parts :=
  let all := groups.flatten
  let first := (all.findIdx? startsLower).getD all.size
  let rec runEnd (k fuel : Nat) : Nat :=
    match fuel with
    | 0 => k
    | fuel + 1 => if all[k]?.any startsLower then runEnd (k + 1) fuel else k
  let last := runEnd first all.size
  match groups with
  | #[words] =>
    if first == words.size then { given := words.pop, family := words.extract (words.size - 1) }
    else
      let last := min last (words.size - 1)
      { given := words.extract 0 first, pre := words.extract first last, family := words.extract last }
  | _ =>
    let before := groups[0]?.getD #[]
    let given := groups.back?.getD #[]
    let suffix := if groups.size > 2 then groups[1]! else #[]
    if first > 0 then { given, suffix, family := before }
    else
      /- A run of small letters that ends at the comma leaves its last word to the family name. -/
      let last := if last == before.size then last - 1 else last
      { given, suffix, pre := before.extract 0 last, family := before.extract last }

/-- Whether a text is one group in braces. -/
def isGroup (text : String) : Bool :=
  text.startsWith "{" && text.endsWith "}" &&
    let (depth, isOne, _) := text.foldl (init := (0, true, 0)) fun (depth, isOne, k) c =>
      let depth := if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth
      (depth, isOne && (depth > 0 || k + 1 == text.length), k + 1)
    depth == 0 && isOne

/-- Leaves only one pair of braces around a name that has several. -/
private def withoutOuterBraces (name : String) : String :=
  let rec go (name : String) (fuel : Nat) : String :=
    match fuel with
    | 0 => name
    | fuel + 1 => let inner := ((name.drop 1).dropEnd 1).copy; if isGroup name && isGroup inner then go inner fuel else name
  go name.trimAscii.copy name.length

/-- Turns white space into single spaces, also where a backslash is before it. -/
private def withPlainSpaces (name : String) : String :=
  let rec go : List Char → List Char
    | '\\' :: c :: rest => if isSpace c then ' ' :: go rest else '\\' :: go (c :: rest)
    | c :: rest => c :: go rest
    | [] => []
  .ofList (go (Unicode.withSingleSpaces name).toList)

/-- What makes a name unusable. -/
inductive Mistake
  | isEmpty | hasManyCommas | hasCommasInARow | hasNoFamily

/-- Reads a name such as \`von Beethoven, Ludwig\`. -/
def parse (name : String) : Except Mistake Parts := do
  let groups := words (withoutOuterBraces (withPlainSpaces name))
  if groups.all (·.isEmpty) && groups.size == 1 then throw .isEmpty
  if groups.size > 3 then throw .hasManyCommas
  if groups.size == 3 && groups[1]!.isEmpty then throw .hasCommasInARow
  let groups := if groups.size > 1 && groups.back!.isEmpty then groups.pop else groups
  let parts := split groups
  if parts.family.isEmpty then throw .hasNoFamily
  return parts

/-! ## Joining words -/

/-- Joins the words of a part with macros that say where a line should rather not end. -/
def join (words : Array String) : String :=
  if words.size == 1 && isGroup words[0]! then words[0]! else
  let isShort := (words[0]!.foldl (init := 0) fun n c => if c == '{' || c == '}' || Unicode.marks.get.contains c then n else n + 1) < 3
  /- Ties, and spaces inside braces. -/
  let fill (word : String) : String := (word.replace " " "\\bibnamedelimb ").replace "~" "\\bibnamedelima "
  let joined := (words.toList.mapIdx fun k word => (k, word)).foldl (init := "") fun result (k, word) =>
    if k == 0 then fill word
    /- After a backslash, a tie is an accent. -/
    else if result.endsWith "\\" then result ++ "~" ++ fill word
    else if k == 1 && isShort || k + 1 == words.size then result ++ "\\bibnamedelima " ++ fill word
    else result ++ "\\bibnamedelimb " ++ fill word
  (joined.replace ".\\bibnamedelima " ".\\bibnamedelimi ").replace ".\\bibnamedelimb " ".\\bibnamedelimi "

/-! ## Initials -/

private def macros : Thunk (Option Regex) := Thunk.mk fun _ => (Regex.parse "\\\\\\p{L}+\\s*(?:\\{([^}]*)\\})?").toOption

private def diacritics : Thunk CharSet := Thunk.mk fun _ => (Unicode.property? "Diacritic").getD {}

/-- Whether a character belongs to the one before it: a mark, a part of a syllable of Korean, or the second half of a flag. -/
private def isJoined (a b : Char) : Bool :=
  let isIn (c : Char) (ranges : List (UInt32 × UInt32)) : Bool := ranges.any fun (first, last) => first <= c.val && c.val <= last
  let flags := [(0x1F1E6, 0x1F1FF)]
  let leading := [(0x1100, 0x115F), (0xA960, 0xA97C)]
  let vowels := [(0x1160, 0x11A7), (0xD7B0, 0xD7C6)]
  let trailing := [(0x11A8, 0x11FF), (0xD7CB, 0xD7FB)]
  let syllables := [(0xAC00, 0xD7A3)]
  let isOpen := isIn a syllables && (a.val - 0xAC00) % 28 == 0
  b.val >= 0x300 && (Unicode.extending.get.contains b || isIn a flags && isIn b flags
    || isIn a leading && isIn b (leading ++ vowels ++ syllables)
    || (isIn a vowels || isOpen) && isIn b vowels
    || isIn a (vowels ++ trailing ++ syllables) && isIn b trailing)

/-- What a reader sees as the first character of a text: a letter with its marks, a syllable, or a flag. -/
def firstCluster (text : List Char) : List Char × List Char :=
  match text with
  | a :: b :: rest => if isJoined a b then let (more, rest) := firstCluster (b :: rest); (a :: more, rest) else ([a], b :: rest)
  | text => (text, [])

/-- What a reader sees as the characters of a text. -/
def clusters (text : String) : Array String :=
  let rec go (rest : List Char) (result : Array String) (fuel : Nat) : Array String :=
    match fuel, rest with
    | 0, _ | _, [] => result
    | fuel + 1, rest => let (first, rest) := firstCluster rest; go rest (result.push (.ofList first)) fuel
  go text.toList #[] text.length

/-- The initial of a word without hyphens. A sign such as a grave accent stays with the letter after it. -/
private def initial (word : String) : String :=
  let (first, rest) := firstCluster (word.toList.dropWhile (· == '{'))
  if first.head?.any diacritics.get.contains then .ofList (first ++ (firstCluster rest).1)
  else if first.head?.any Unicode.dashes.get.contains then "-" else .ofList first

private def splitDashes (word : String) : List String :=
  word.toList.splitOnP Unicode.dashes.get.contains |>.map String.ofList

/-- A word without its hyphens next to a brace, as in `Jean{-}Luc`. They do not divide it. -/
private def withoutProtected (word : String) : String :=
  let isDash := Unicode.dashes.get.contains
  let rec go : List Char → List Char
    | '{' :: c :: rest => if isDash c then go ('{' :: rest) else '{' :: go (c :: rest)
    | c :: '}' :: rest => if isDash c then go ('}' :: rest) else c :: go ('}' :: rest)
    | c :: rest => c :: go rest
    | [] => []
  .ofList (go word.toList)

/-- The initials of a word with hyphens. One at its start or end does not make it such a word, but others at the start count then. -/
private def hyphenated (word : String) : String :=
  let divided := withoutProtected word
  if ((divided.toList.drop 1).dropLast).any Unicode.dashes.get.contains then
    let words := (splitDashes divided).reverse.dropWhile (·.isEmpty)
    "-".intercalate (words.reverse.map initial)
  else initial word

/-- The words of a text, which end at spaces and ties outside braces. An empty text is an empty word. -/
private def outerWords (text : String) : List String :=
  let (words, word, _) := text.foldl (init := (([] : List String), "", 0)) fun (words, word, depth) c =>
    if depth == 0 && (isSpace c || c == '~') then
      /- Several spaces count as one, but one at the start has an empty word before it. -/
      if word.isEmpty && !words.isEmpty then (words, "", depth) else (word :: words, "", depth)
    else (words, word.push c, if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)
  (if word.isEmpty && !words.isEmpty then words else word :: words).reverse

/-- The initials of the words of a part. -/
def initials (words : Array String) (ignored : Array Removal) : Array String :=
  let strip (text : String) : String := Removal.apply ignored "" text
  let removeMacros (text : String) : String :=
    let result : Except String String := do
      let some macros := macros.get | return text
      macros.replace text fun found => return found.group 1
    result.toOption.getD text
  if words.size == 1 && words[0]!.startsWith "{" && words[0]!.endsWith "}" then
    let inner := ((words[0]!.drop 1).dropEnd 1).copy
    #[initial (removeMacros ((strip inner).map fun c => if isSpace c then '_' else c))]
  else
    let words := outerWords (removeMacros (strip ("~".intercalate words.toList)))
    (words.map fun word =>
      if word.startsWith "{" && word.endsWith "}" then initial ((word.drop 1).dropEnd 1).copy
      else hyphenated word).toArray

/-- A part of a name from its words. -/
def part (words : Array String) (ignored : Array Removal) : NamePart where
  text := if words.size == 1 && isGroup words[0]! then ((words[0]!.drop 1).dropEnd 1).copy else "~".intercalate words.toList
  joined := join words
  initials := initials words ignored

/-! ## Hashes -/

/-- What of a text counts for whether two names are the same. Of macros, a trace is left. Accents are letters of their own here. -/
def normalizeForHash (text : String) : String :=
  let text := if text.contains '\\' then Unicode.nfd text else text
  let rec go (rest : List Char) (result : String) (fuel : Nat) : String :=
    match fuel, rest with
    | 0, _ | _, [] => result
    | fuel + 1, '\\' :: c :: rest =>
      if Unicode.isLetter c then
        let (name, rest) := (c :: rest).span Unicode.isLetter
        go (rest.dropWhile isSpace) (result ++ .ofList name ++ ":") fuel
      else go (rest.dropWhile isSpace) (result ++ toString c.toNat ++ ":") fuel
    | fuel + 1, c :: rest =>
      go rest (if isSpace c || c == '.' || c == '~' || c == '{' || c == '}' then result else result.push c) fuel
  Unicode.nfc (go text.toList "" text.length)

end Biber.Names

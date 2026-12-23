import Std.Data.HashSet

/-!
# Where in a database an entry is

Biber says which entry something is wrong with, but not where that is. One more line in its log does:

    [12] leanbiber> WARN - book entry 'knuth84' (refs.bib): Invalid format '1984-13' of date field 'date' - ignoring
       -- refs.bib, line 7: date = {1984-13},

So does one in the log of BibTeX, whose styles name an entry by its key as well:

    Warning--empty journal in knuth84
       -- refs.bib, line 5: @article{knuth84

If BibTeX cannot read a database, it does say where, but it names the file as the document does. That can be from the folder of the root
file. For a key that no database has, the line says where the document cites it.

When LaTeX complains about the bibliography that one of the two has made, it only says where in that it is, and nobody can open
that. So the place in the database comes after LaTeX's log.
-/

namespace Net.Databases

/-- A file with entries that BibTeX or Biber has read. -/
structure Database where
  /-- What the document calls it. -/
  name : String
  /-- Where it is in the project. -/
  path : String
  lines : Array String
  /-- Where the entries with a key begin, and where the one after each does, as numbers of lines from 0. -/
  entries : Std.HashMap String (List (Nat × Nat))
  /-- The keys, each under itself in small letters. -/
  keys : Std.HashMap String String

private def breaksIn (text : String.Slice) : Nat :=
  text.foldl (fun count c => if c == '\n' then count + 1 else count) 0

/-- The key of the entry that a text has after its `@`, and how many lines further down that is. -/
private def key? (text : String) : Option (String × Nat) := do
  let type := (text.takeWhile Char.isAlphanum).copy
  guard (!["string", "preamble", "comment"].contains type.toLower)
  let entry := (text.drop type.length).trimAsciiStart
  guard (entry.startsWith "{" || entry.startsWith "(")
  let rest := (entry.drop 1).trimAsciiStart
  let key := (rest.takeWhile fun c => !c.isWhitespace && c != ',' && c != '}' && c != ')').copy
  guard (!key.isEmpty)
  return (key, breaksIn text - breaksIn rest)

/-- Finds the entries of a file. Those after a mistake are found, too. -/
def Database.ofText (name path text : String) : Database :=
  let pieces := text.splitOn "@"
  let (found, last) := pieces.tail.foldl (init := (#[], breaksIn (pieces.headD ""))) fun (found, line) piece =>
    ((key? piece).elim found fun (key, further) => found.push (key, line + further), line + breaksIn piece)
  let found := found.toList
  let entries := (found.zip ((found.drop 1).map (·.2) ++ [last + 1])).foldr (init := ∅) fun ((key, start), stop) entries =>
    entries.alter key fun others => some ((start, stop) :: others.getD [])
  let keys := found.foldr (init := ∅) fun (key, _) keys => keys.insert key.toLower key
  { name, path, lines := (text.splitOn "\n").toArray, entries, keys }

/-- The first entry with a key, and how that is written there. To BibTeX, capitals and small letters are the same. -/
private def first? (databases : List Database) (key : String) : Option (String × Database × Nat × Nat) :=
  databases.findSome? fun database => do
    let key ← if database.entries.contains key then some key else database.keys[key.toLower]?
    return (key, database, ← (← database.entries[key]?).head?)

/-- What a complaint has between quotation marks, each with what comes before it. -/
private def quotedIn (complaint : String) : List (String × String) :=
  ["'", "\""].flatMap fun mark =>
    let parts := complaint.splitOn mark
    (parts.zip (parts.drop 1)).filter fun (_, part) => !part.isEmpty && part.trimAscii.copy == part

/-- The name of the field in a line, and its value if that ends there, too. -/
private def fieldIn (line : String) : String × String :=
  match line.splitOn "=" with
  | name :: value@(_ :: _) =>
    let isAround (c : Char) : Bool := c.isWhitespace || "{}\",".contains c
    (name.trimAscii.copy.toLower, (("=".intercalate value).dropWhile isAround |>.dropEndWhile isAround).copy)
  | _ => ("", "")

/-- Ways to tell that a line of an entry is what a word in a complaint is about, the surest first. -/
private def signs : List (String → String → Bool) := [
  fun line word => (fieldIn line).1 == word.toLower,
  fun line word => (fieldIn line).2 == word,
  fun line word => line.contains word]

/-- A line in as much space as there is in a list. -/
private def shown (line : String) : String :=
  (line.trimAscii.take 60).trimAsciiEnd.copy

/-- Where an entry is that begins in one line and ends before another, or the first line in it that a sign finds for one of the words, with
what is there. -/
private def describe (database : Database) (key : String) (start stop : Nat) (signs : List (String → String → Bool))
    (words : List String) : Option String := do
  let { path, lines, .. } := database
  let fields := (List.range' (start + 1) (stop - start - 1)).filterMap fun number => (lines[number]?).map (number, ·)
  match signs.findSome? fun sign => words.findSome? fun word => fields.find? (sign ·.2 word) with
  | some (number, line) => return s!"{path}, line {number + 1}: {shown line}"
  | none =>
    let before := ((← lines[start]?).splitOn key).headD ""
    return s!"{path}, line {start + 1}: {(before ++ key).trimAscii}"

/-- The key that no database has, if that is what a complaint of Biber or BibTeX is about. -/
private def missing? (complaint : String) : Option String := do
  let rest ← complaint.dropPrefix? "I didn't find a database entry for "
  let mark := (rest.take 1).copy
  guard (mark == "'" || mark == "\"")
  let key :: _ :: _ := (rest.drop 1).copy.splitOn mark | none
  return key

/-- Where the entry is that Biber complains about, or the field in it, with what is there. `cited?` says where the document cites a key. -/
private def place? (databases : List Database) (cited? : String → Option String) (complaint : String) : Option String := do
  if let some place := complaint.dropPrefix? "BibTeX subsystem: " then
    let name :: rest :: _ := place.copy.splitOn ", line " | none
    let number ← (rest.takeWhile Char.isDigit).copy.toNat?
    let { path, lines, .. } ← databases.find? (·.name == name)
    return s!"{path}, line {number}: {shown (← lines[number - 1]?)}"
  if let some key := missing? complaint then return ← cited? key
  let quoted := quotedIn complaint
  let (likely, others) := quoted.partition (·.1.endsWith "entry ")
  let named := databases.filter fun { name, .. } => complaint.contains s!"in file '{name}'"
  let databases := if named.isEmpty then databases else named
  let (key, database, start, stop) ← (likely ++ others).findSome? fun (_, key) =>
    databases.findSome? fun database => do
      let entries ← database.entries[key]?
      -- Biber uses the first entry with a key and complains about the others.
      let entry ← if complaint.startsWith "Duplicate entry key" then entries.getLast? else entries.head?
      return (key, database, entry)
  let words := (quoted.filter fun (before, word) => word != key && !before.endsWith "section ").map (·.2)
  describe database key start stop signs words

/-- The same for a complaint of BibTeX. Its styles name the key without quotation marks, mostly at the end. -/
private def placeForBibtex? (databases : List Database) (cited? : String → Option String) (complaint : String) : Option String := do
  if let some key := missing? complaint then return ← cited? key
  let words := (complaint.splitToList fun c => c.isWhitespace || c == '"' || c == ',').filter (!·.isEmpty)
  let (key, database, start, stop) ← words.reverse.findSome? (first? databases)
  describe database key start stop (signs.take 2) (words.filter (·.toLower != key.toLower))

/-- What Biber complains about in a line of its log, if it does. -/
private def complaint? (line : String) : Option String :=
  ["> WARN - ", "> ERROR - "].findSome? fun mark =>
    match line.splitOn mark with
    | _ :: rest@(_ :: _) => some (mark.intercalate rest)
    | _ => none

/-- The files that BibTeX or Biber has read, by its log. -/
def readIn (log : String) : List String :=
  (log.splitOn "\n").filterMap fun line =>
    match line.splitOn "> INFO - Found BibTeX data source '", line.dropPrefix? "Database file #" with
    | [_, name], _ => (name.dropSuffix? "'").map (·.copy)
    | _, some rest => ((rest.dropWhile Char.isDigit).dropPrefix? ": ").map (·.copy)
    | _, _ => none

/-- What BibTeX complains about in a line of its log if it does not say where that is, and whether the next line belongs to it. -/
private def unplaced? (line next : String) : Option (String × Bool) :=
  if next.startsWith "refers to entry " then some (s!"{line} {next}", true)
  else if next.startsWith "while executing-" then some (line, true)
  else if next.startsWith "--line " then none
  else (line.dropPrefix? "Warning--").map (·.copy, false)

/-- The complaints in a log of Biber or BibTeX. -/
private def complaintsIn (log : String) : List String :=
  let lines := log.splitOn "\n"
  (lines.zip (lines.drop 1 ++ [""])).filterMap fun (line, next) => (complaint? line).or ((unplaced? line next).map (·.1))

/-- The keys that no database has, by such a log. -/
def missingIn (log : String) : List String := (complaintsIn log).filterMap missing?

/-- The files that it has read, but none if it complains about nothing in them. -/
def readFor (log : String) : List String :=
  if (complaintsIn log).all fun complaint => (missing? complaint).isSome then [] else readIn log

/-- Adds to a log of Biber or BibTeX where the entries are that it complains about. `databases` are the files that it has read, and
`cited?` says where the document has a key. -/
def explain (log : String) (databases : List Database) (cited? : String → Option String) : String :=
  "\n".intercalate (go (log.splitOn "\n"))
where
  noted (place : Option String) : List String := (place.map (s!"   -- {·}")).toList
  go : List String → List String
    | line :: next :: rest =>
      match complaint? line, unplaced? line next with
      | some complaint, _ => line :: noted (place? databases cited? complaint) ++ go (next :: rest)
      | none, some (complaint, true) => line :: next :: noted (placeForBibtex? databases cited? complaint) ++ go rest
      | none, some (complaint, false) => line :: noted (placeForBibtex? databases cited? complaint) ++ go (next :: rest)
      | none, none => line :: go (next :: rest)
    | lines => lines

/-- Names the files in the complaints of BibTeX by their paths in the project. -/
def withPaths (log : String) (path : String → IO String) : IO String := do
  let lines ← (log.splitOn "\n").mapM fun line => do
    let [complaint, name] := line.splitOn " of file " | return line
    unless complaint.contains "--line " do return line
    return s!"{complaint} of file {← path name}"
  return "\n".intercalate lines

/-! ### From a bibliography back to the databases -/

/-- What comes after the bracket that ends an optional argument. One in braces does not. -/
private def afterOption : (depth : Nat) → List Char → List Char
  | 0, ']' :: rest => rest
  | depth, '{' :: rest => afterOption (depth + 1) rest
  | depth, '}' :: rest => afterOption (depth - 1) rest
  | depth, _ :: rest => afterOption depth rest
  | _, [] => []

/-- The key of the item that starts with a line, as BibTeX's styles write it or as Biber does. It can be in one of the `others`
after that.

    \bibitem[{Knuth(1984)}]{knuth84}
    \entry{knuth84}{book}{}{}
-/
private def itemKey? (first : String) (others : List String) : Option String := do
  let start := first.trimAsciiStart
  let start ← start.dropPrefix? "\\bibitem" <|> start.dropPrefix? "\\entry"
  let lines := (start.copy :: others.take 20).map fun line => (line.takeWhile (· != '%')).copy
  let rest := ("\n".intercalate lines).toList.dropWhile Char.isWhitespace
  let rest := if rest.head? == some '[' then afterOption 0 rest.tail else rest
  let '{' :: rest := rest.dropWhile Char.isWhitespace | none
  return (String.ofList (rest.takeWhile (· != '}'))).trimAscii.copy

/-- Where the items of a bibliography begin, as numbers of lines from 1, each with its key. The end of all has none. -/
def itemsIn (bibliography : String) : Array (Nat × Option String) :=
  go 1 (bibliography.splitOn "\n") #[]
where
  go (number : Nat) : List String → Array (Nat × Option String) → Array (Nat × Option String)
    | [], items => items
    | line :: rest, items =>
      let isEnd := line.trimAsciiStart.startsWith "\\end{thebibliography}"
      let key? := itemKey? line rest
      go (number + 1) rest (if isEnd || key?.isSome then items.push (number, key?) else items)

/-- The words of a text, and the signs in it that mean something to TeX. -/
private def wordsIn (text : String) : List String :=
  let (words, word) := text.toLower.foldl (init := ([], "")) fun (words, word) char =>
    if char.isAlphanum then (words, word.push char)
    else ((if "&_^#%$~\\".contains char then [char.toString] else []) ++ (if word.isEmpty then [] else [word]) ++ words, "")
  (if word.isEmpty then words else word :: words).reverse

/-- Where in the databases a line of a bibliography comes from, with what is there. TeX has complained when it had read `passage`,
so this is the line of the entry that has the last of these words, and as many as possible of those before. If they do not tell,
it is the first line. -/
def origin? (databases : List Database) (items : Array (Nat × Option String)) (line : Nat) (passage : String) : Option String := do
  let key ← (← (items.takeWhile (·.1 ≤ line)).back?).2
  let (_, { path, lines, .. }, start, stop) ← first? databases key
  let fields := (List.range' (start + 1) (stop - start - 1)).filterMap fun number => (lines[number]?).map (number, wordsIn ·)
  let likely := (wordsIn passage).foldr (init := fields) fun word likely =>
    let found := likely.filter (·.2.contains word)
    if found.isEmpty then likely else found
  let number := if likely.length == fields.length then start else likely.head?.elim start (·.1)
  return s!"{path}, line {number + 1}: {shown (← lines[number]?)}"

end Net.Databases

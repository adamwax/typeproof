import Net.Origins

/-!
# Where the document cites something

BibTeX and Biber name a key that no database has, but not where the document has it. LaTeX writes every key that it comes to into an
auxiliary file, and `leantex` notes where each `\write` was. From that comes one more line for their logs:

    Warning--I didn't find a database entry for "knuth85"
       -- chapters/intro.tex, line 12: as shown by \cite{knuth85}
-/

namespace Net.Citations

/-- The keys in a line of an auxiliary file, if it says what the document cites. The package `biblatex` has a command of its own for that. -/
private def keysIn (line : String) : List String :=
  let last? (command : String) : Option String := do
    return (← (← ((← line.dropPrefix? command).copy.splitOn "}{").getLast?).dropSuffix? "}").copy
  match last? "\\citation{", last? "\\abx@aux@cite{" with
  | some keys, _ => keys.splitOn ","
  | none, some key => [key]
  | none, none => []

/-- Says where the document has some keys, as far as the `notes` of `leantex` tell. `read` gets a file by its name. -/
def find (keys : List String) (notes : String) (read : String → IO ByteArray) : IO (Std.HashMap String String) := do
  let mut places := ∅
  let written := ((notes.splitOn "\n").filterMap fun note => ((note.splitOn "\t").head?).filter (·.endsWith ".aux")).eraseDups
  for file in written do
    let origins := Origins.find notes file
    let mut offset := 0
    for line in Origins.linesOf (← read file) do
      for key in keysIn (.fromUTF8Lossy line) do
        if keys.contains key && !places.contains key then
          if let some origin := Origins.at? origins offset then
            places := places.insert key (origin.describe (Origins.linesOf (← read origin.source)))
      offset := offset + line.size + 1
  return places

end Net.Citations

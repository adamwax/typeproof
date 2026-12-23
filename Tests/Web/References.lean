import Tests.Web.Places

/-! Going from a reference in the PDF to its entry in a database and back. -/

open Collab Web
open Pdf (Sources)

namespace WebTests

/-- Words as a database spells them, and as they are compared. -/
def wordTests : Check Unit := do
  for (source, expected) in ([
      ("Knuth, Donald E.", ["knuth", "donald", "e"]), ("Erd{\\H o}s", ["erdos"]), ("Erd\\H{o}s", ["erdos"]), ("Erd{\\o}s", ["erdos"]),
      ("Erd\\o s", ["erdos"]), ("M\\\"uller", ["muller"]), ("M{\\\"{u}}ller", ["muller"]), ("Müller", ["muller"]),
      ("\\'Etienne", ["etienne"]), ("Stra{\\ss}e", ["strasse"]), ("Straße", ["strasse"]), ("{\\O}rsted", ["orsted"]),
      ("\\AA ngstr\\\"om", ["angstrom"]), ("The {Art} of {TeX}nology", ["the", "art", "of", "texnology"]),
      ("\\emph{Fine} print", ["fine", "print"]), ("para\\-graph", ["paragraph"]), ("1119--1184", ["1119", "1184"]), ("a~b", ["a", "b"]),
      ("$O(n\\log n)$", ["o", "n", "n"]), ("", [])] : List (String × List String)) do
    let words := Word.ofSource source
    expect s!"the words of {source}" (words.map (·.letters)).toList expected
    let letters := source.toList.toArray
    check s!"they are where they say {source}" <| words.all fun { start, stop, .. } =>
      start < stop && stop ≤ letters.size && letters[start]?.any (fun c => c.isAlphanum || c.toNat ≥ 0x80 || c == '\\')
  let page := PageText.ofSpans #[setAt 50 100 "Breaking Pàra-", setAt 50 112 "graphs, 2nd ed."]
  expect "words go on after the end of a line" ((Word.ofPage page).map fun { letters, start, stop } => (letters, start, stop)).toList
    [("breaking", 0, 8), ("paragraphs", 9, 21), ("2nd", 23, 26), ("ed", 27, 29)]

def databaseText : String := "% Books and papers
@string{spe = \"Software: Practice and Experience\"}

@article{knuth:lines,
  author = {Donald E. Knuth and Michael F. Plass},
  title = {Breaking Paragraphs into Lines},
  journal = spe, volume = 11, pages = {1119--1184}, year = 1981,
}

@book{erdos,
  author = \"Paul Erd{\\o}s\", editor = {Joel Spencer},
  title = {The {Art} of Counting},
  publisher = {MIT Press}, year = 1973 }

@article{knuth:prose, author = {Donald E. Knuth}, title = {Literate Programming},
  journal = {The Computer Journal}, volume = 27, pages = {97--111}, year = 1984}
"

def citingText : String := "\\documentclass{article}\nSee \\cite{erdos}.\n\\bibliography{refs}\n"

/-- The lines of the list of references. In the font of these pages, 371 is an ø. -/
def referenceLines : List String := [
  "[1] P. Erd\\371s. The Art of Counting. MIT Press, 1973.",
  "[2] D. E. Knuth and M. F. Plass. Breaking para-",
  "graphs into lines. Software: Practice and Exp-",
  "erience, 11:1119-1184, 1981.",
  "[3] The proofs of both are in the appendix below."]

/-- The thesis with a database, and a list of references on the second page. -/
def cited : Backend := { thesis with
  tree := (thesis.tree.change (.create "d5" { parent := none, name := "refs.bib", kind := .file })).getD ∅
  docs := (thesis.docs.insert "d5" (.ofText (.ofString databaseText))).insert "d1" (.ofText (.ofString citingText))
  pdf := some (paperWith [["See [1]."], referenceLines] (space := 300))
  sources := some {
    files := #[{ name := "d1", lists := #[42] }]
    pages := #[pageOf (following 0 24 "See " ++ made 0 28 "[1]" ++ following 0 40 "."),
      pageOf (made 0 42 ((String.join referenceLines).replace "\\371" "o"))] } }

def toEntryTests : Check Unit := do
  expect "the list is made where the test says" ((citingText.drop 42).take 13).copy "\\bibliography"
  let session := widen (openThesis cited)
  /- How far a letter is from the start of its line. Spaces are not as wide as letters. -/
  let place (line letter : Nat) : Float :=
    (((referenceLines.getD line "").replace "\\371" "ø").toList.take letter).foldl (fun place c => place + if c == ' ' then 3 else 5) 1
  let click (session : Session) (line letter : Nat) (clicks : Nat := 2) : Session := (clickAt session 1 line (place line letter) clicks).settle
  for (name, line, letter, expected) in ([
      ("a word of a title leads to the entry", 0, 20, "Art"), ("a name with an accent", 0, 9, "Erd{\\o}s"), ("a year", 0, 48, "1973"),
      ("a word that goes on in the next line", 1, 45, "Paragraphs"), ("so does its other part", 2, 1, "Paragraphs"),
      ("an initial leads to the name", 1, 4, "Donald"), ("also in the middle", 1, 20, "Michael"), ("and to the right one", 0, 4, "Paul"),
      ("a number", 3, 10, "11"), ("one of two pages", 3, 19, "1184"),
      ("what no entry says leads to the key of its entry", 0, 1, "erdos"), ("which can have several parts", 1, 1, "knuth:lines")] :
      List (String × Nat × Nat × String)) do
    expect name (selectedIn (click session line letter)) (some "d5", expected)
  let there := click session 0 20
  expect "with the keyboard" there.browser.focused (there.called "Source")
  expect "a note in the list leads to the command that shows the list" (selectedIn (click session 4 10)) (some "d1", "\\bibliography")
  expect "a citation leads to where it is" (selectedIn (clickOn session 0 0 5 2).settle) (some "d1", "\\cite")

  let clicked := clickAt session 1 0 (place 0 20) 2
  let asked := { clicked with outgoing := [] }
  expect "until the database is here, nothing changes on screen" (selectedIn asked) (some "d1", "")
  expect "once it is, it is not asked for again" (click there 1 4).backend.requests.length there.backend.requests.length
  let grace (op : Op) : Session := (there.remote "grace" "d5" op).settle
  let edited := grace [.insert "@misc{other, title = {Art}}\n"]
  expect "what others wrote does not mislead" (selectedIn (click edited 0 9)) (some "d5", "Erd{\\o}s")
  let before := ((databaseText.splitOn "@book").headD "").length
  let changed := grace [.retain before, .insert "@misc{erdos:draft, author = {Paul Erd\\o{}s}}\n"]
  expect "nor what is a little like it" (selectedIn (click changed 0 9)) (some "d5", "Erd{\\o}s")
  let dropped := grace [.delete databaseText.length, .insert "@misc{else, title = {Something Else}}\n"]
  expect "a reference whose entry is gone leads to the command" (selectedIn (click dropped 0 20)) (some "d1", "\\bibliography")
  let alone := widen (openThesis { cited with tree := thesis.tree })
  expect "as it does without a database" (selectedIn (click alone 0 20)) (some "d1", "\\bibliography")
  let whole := click session 2 1 3
  let button := (whole.click "Show this place in the source").settle
  expect "a whole reference leads to its entry" (selectedIn button).1 (some "d5")
  expect "no mistakes on the way to an entry"
    (there.browser.mistakes ++ edited.browser.mistakes ++ dropped.browser.mistakes ++ button.browser.mistakes) #[]

def toReferenceTests : Check Unit := do
  let session := (widen (openThesis cited)).click "refs.bib" |>.settle
  /- Puts the caret after some text of the database, and asks where it is in the PDF. -/
  let jump (before : String) : Session := (toPdfTests.doing' session before).press "Enter" { command := true, shift := true } |>.settle
  let shown (session : Session) : Option String := session.workspace.viewer.copied
  for (name, before, expected) in ([
      ("a word of an entry is shown in the reference", "{Ar", "Art"), ("a name with an accent", "Erd{\\o", "Erdøs"),
      ("a name of which the reference has the initial", "author = {Don", "D"),
      ("what the reference lacks leads to all of it", "Joel Spe", "[1] P. Erdøs. The Art of Counting. MIT Press, 1973."),
      ("also the key", "@article{knuth:l",
        "[2] D. E. Knuth and M. F. Plass. Breaking paragraphs into lines. Software: Practice and Experience, 11:1119-1184, 1981."),
      ("and the kind of the entry", "@bo", "[1] P. Erdøs. The Art of Counting. MIT Press, 1973.")] : List (String × String × String)) do
    expect name (shown (jump before)) (some expected)
  let far := jump "{Ar"
  check "which comes into view" (far.workspace.viewer.shown.top > 0)
  expect "the database keeps the keyboard" far.browser.focused (far.called "Source")
  let missing := jump "Literate"
  check "an entry that is not cited says so" (missing.says "Nothing in the PDF comes from this entry." && shown missing == none)
  expect "no mistakes on the way to a reference" (far.browser.mistakes ++ missing.browser.mistakes) #[]

def referencesTests : Check Unit := do
  wordTests
  toEntryTests
  toReferenceTests

end WebTests

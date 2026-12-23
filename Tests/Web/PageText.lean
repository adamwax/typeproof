import Tests.Web.Check
import Web.PageText

/-! How the words on a PDF page become text that can be copied, and where in it a point of the page is. -/

open Web

namespace WebTests

/-- How wide a letter is in the font of these tests, in units of its size. -/
def letterWidth (c : Char) : Float := if c == ' ' then 0.3 else 0.4 + 0.02 * (c.toNat % 7).toFloat

/-- Sets words in a line, with the left end of the baseline at a point of the page. -/
def setAt (x y : Float) (text : String) (size : Float := 10) : Pdf.TextSpan :=
  let ends := text.foldl (init := #[]) fun ends c => ends.push (ends.back?.getD 0 + letterWidth c)
  { text, width := ends.back?.getD 0, place := { a := size, d := -size, e := x, f := y }, ends }

def widthOf (span : Pdf.TextSpan) : Float := span.width * span.place.a

/-- Sets a line whose words are spread over a width. -/
def spread (x y width : Float) (words : String) (size : Float := 10) : Array Pdf.TextSpan :=
  let spans := ((words.splitOn " ").map (setAt 0 y · size)).toArray
  let gap := (width - (spans.map widthOf).sum) / (max 1 (spans.size - 1)).toFloat
  (spans.foldl (init := (#[], x)) fun (set, x) span =>
    (set.push { span with place := { span.place with e := x } }, x + widthOf span + gap)).1

/-- Sets a paragraph of these lines, as wide as its first one and all the same length but for the last. -/
def setLines (x y : Float) (lines : List String) (width : Float := 200) (indent : Float := 0) : Array Pdf.TextSpan :=
  (lines.zipIdx.map fun (line, index) =>
    let y := y + 12 * index.toFloat
    let indent := if index == 0 then indent else 0
    if index + 1 == lines.length then #[setAt (x + indent) y line] else spread (x + indent) y (width - indent) line).toArray.flatten

/-- Sets a paragraph with a large first letter, which is as tall as some of its lines. -/
def setInitial (x y : Float) (letter : String) (lines : List String) (tall : Nat := 2) (width : Float := 200) (gap : Float := 1) :
    Array Pdf.TextSpan :=
  let below := 12 * (tall - 1).toFloat
  let large := setAt x (y + below) letter ((below + 7) / 0.66)
  #[large] ++ (lines.zipIdx.map fun (line, index) =>
    let (y, indent) := (y + 12 * index.toFloat, if index < tall then widthOf large + gap else 0)
    if index + 1 == lines.length then #[setAt (x + indent) y line] else spread (x + indent) y (width - indent) line).toArray.flatten

/-- What is copied for the characters from `start` to `stop` if there is no other page. -/
def copy (text : PageText) (start stop : Nat) : String := text.copied (PageText.addWords {} text) start stop

def copyAll (spans : Array Pdf.TextSpan) : String :=
  let text := PageText.ofSpans spans
  copy text 0 text.length

/-- How a line looks, from left to right, by Unicode's algorithm. `isFromRight` tells how the line is read as a whole. -/
def runsOf (isFromRight : Bool) (text : String) (areShown : Bool := true) : List (Bool × String) :=
  let letters := (text.toList.map (·.val)).toArray
  let outline := Font.OpenType.Bidi.Outline.of letters 0 (some (if isFromRight then 1 else 0))
  (Font.OpenType.Bidi.order outline.levels).toList.map fun { start, stop, isRightToLeft } =>
    let part := (letters.extract start stop).toList.map fun letter => Char.ofNat letter.toNat
    (isRightToLeft, .ofList (if !isRightToLeft then part else if areShown then part.reverse.map Reading.turned else part.reverse))

def shown (isFromRight : Bool) (text : String) (areShown : Bool := true) : String :=
  "".intercalate ((runsOf isFromRight text areShown).map (·.2))

/-- Sets a paragraph that is read from the right. All lines but the last are equally long. `drops` says how far below the one before each
is. -/
def setFromRight (x y : Float) (lines : List String) (width : Float := 200) (areShown : Bool := true) (drops : List Float := []) :
    Array Pdf.TextSpan :=
  (lines.zipIdx.map fun (line, index) =>
    let y := y + ((List.range index).map fun index => drops.getD index 12).sum
    let words := shown true line areShown
    let span := setAt 0 y words
    if index + 1 == lines.length then #[{ span with place := { span.place with e := x + width - widthOf span } }]
    else spread x y width words).toArray.flatten

/-- Sets a line from its right end on, with each letter for itself where one reads it from the right. -/
def setBackwards (right y : Float) (line : String) : Array Pdf.TextSpan :=
  ((runsOf true line).reverse.flatMap fun (isFromRight, text) => if isFromRight then text.toList.reverse.map (.singleton ·) else [text]).foldl
    (init := (#[], right)) (fun (set, right) text =>
      let left := right - widthOf (setAt 0 y text)
      (if text == " " then set else set.push (setAt left y text), left)) |>.1

def hebrew : List String := ["הספרייה פתוחה בכל יום (גם בחגים), וביום שני", "קראו בה 1250 איש את הספר Principia Mathe-", "matica מאת Newton, שיצא לאור בשנת 1687."]

def hebrewText : String := "הספרייה פתוחה בכל יום (גם בחגים), וביום שני קראו בה 1250 איש את הספר Principia Mathematica מאת Newton, שיצא לאור בשנת 1687."

/-- Sets a reference of these lines. Its first line sticks out, and all are full but for the last. -/
def setReference (y : Float) (lines : List String) (left : Float := 50) : Array Pdf.TextSpan :=
  (lines.zipIdx.map fun (line, index) =>
    let left := if index == 0 then left else 60
    if index + 1 == lines.length then #[setAt left (y + 12 * index.toFloat) line]
    else spread left (y + 12 * index.toFloat) (250 - left) line).toArray.flatten

def wordy : List String := ["These lines are as long as one another, be-", "cause they belong to one well-known para-", "graph that somebody typeset."]

def wordyText : String := "These lines are as long as one another, because they belong to one well-known paragraph that somebody typeset."

def begun : List String := ["HE letter at the start is as tall as", "a few of these lines, which are be-", "side it, and the others go on below", "it as in any other paragraph."]

def begunText : String := "THE letter at the start is as tall as a few of these lines, which are beside it, and the others go on below it as in any other paragraph."

def readingTests : Check Unit := do
  let accent (mark letter : String) (x : Float) : Array Pdf.TextSpan := #[setAt x 100 mark, setAt (x - 0.2) 100 letter]
  let up (x y : Float) (text : String) : Pdf.TextSpan := { setAt x y text with place := { a := 0, b := -10, c := -10, d := 0, e := x, f := y } }
  let code (y : Float) (text : String) : Pdf.TextSpan :=
    { setAt 50 y text with width := 0.5 * text.length.toFloat, ends := (Array.range text.length).map fun index => 0.5 * (index + 1).toFloat }
  let cases : List (String × Array Pdf.TextSpan × String) := [
    ("words apart have a space between them", #[setAt 50 100 "two", setAt 67 100 "words"], "two words"),
    ("letters that touch do not", #[setAt 50 100 "V", setAt 53.9 100 "ery"], "Very"),
    ("a space that the file has is not doubled", #[setAt 50 100 "two ", setAt 67 100 "words"], "two words"),
    ("nor is one that does not show", #[setAt 50 100 "two", setAt 64 100 " ", setAt 67 100 "words"], "two words"),
    ("lines become a paragraph, and hyphens at their ends go", setLines 50 100 wordy, wordyText),
    ("the hyphen of a compound word stays", setLines 50 100 ["Another word that is well-", "known, and that this page also has as well-", "known, not only at the end of a line but in well-known places."],
      "Another word that is well-known, and that this page also has as well-known, not only at the end of a line but in well-known places."),
    ("one after a dash and before a number, too", setLines 50 100 ["One can read about this on the pages 17–", "19, and more about it is in the old ISO-", "8859 standard."],
      "One can read about this on the pages 17–19, and more about it is in the old ISO-8859 standard."),
    ("a paragraph ends where its last line is short", setLines 50 100 wordy ++ setLines 50 136 wordy,
      s!"{wordyText}\n{wordyText}"),
    ("or the next one is indented", spread 50 100 200 "This one ends right here at the margin." ++
      setLines 50 112 ["Indented, and as long as the other one,", "with an end."] (indent := 15),
      "This one ends right here at the margin.\nIndented, and as long as the other one, with an end."),
    ("columns follow each other", setLines 50 100 wordy ++ setLines 300 100 ["and go on in the next column with words", "of the same sentence."],
      s!"{wordyText}\nand go on in the next column with words of the same sentence."),
    ("a sentence can go on in the next column", spread 50 100 200 "The first line of a column is as long as" ++ spread 50 112 200 "the second one, and both of them are full,", "")
      |> fun (name, spans, _) => (name, spans ++ setLines 300 100 ["so that this comes right after them, just", "as if it were below."],
        "The first line of a column is as long as the second one, and both of them are full, so that this comes right after them, just as if it were below."),
    ("exponents and indices stay in the line", #[setAt 50 100 "x", setAt 54.6 96 "2" 7, setAt 58 102 "i" 7, setAt 62.5 100 "+ y"], "x2i + y"),
    ("both parts of a fraction as well", #[setAt 50 100 "a =", setAt 68 96 "b" 7, setAt 68 104 "c" 7, setAt 74 100 "d"], "a = b c d"),
    ("also of one in an exponent", #[setAt 50 100 "e", setAt 54.6 93 "ab" 5, setAt 54.6 98.5 "4" 5, setAt 61 100 "= x"], "eab 4 = x"),
    ("a large first letter belongs to its word", setInitial 50 100 "T" begun, begunText),
    ("also if it is taller", setInitial 50 100 "T" begun 3, begunText),
    ("which the lines beside it do not start", #[setAt 50 82 "A heading"] ++ setInitial 50 100 "T" ["HE letter is beside this sentence.", "Another one starts here and then goes", "on below the letter."],
      "A heading\nTHE letter is beside this sentence. Another one starts here and then goes on below the letter."),
    ("or is a word by itself", setInitial 50 100 "A" ["letter can be a word at the start of", "a paragraph."] (gap := 5), "A letter can be a word at the start of a paragraph."),
    ("so do the cells of a table where a row is below another", #[setAt 50 100 "name", setAt 80 94.5 "one", setAt 110 94.5 "another one",
      setAt 80 105.5 "two", setAt 140 105.5 "three"], "name one\tanother one two\tthree"),
    ("cells of a table are apart", #[setAt 50 100 "one", setAt 120 100 "two", setAt 50 112 "three", setAt 120 112 "four"], "one\ttwo\nthree\tfour"),
    ("accents go to their letters", accent "´" "e" 50 ++ accent "¨" "ı" 60 ++ accent "˙" "x" 70, "é ï ẋ"),
    ("and strokes to their signs", #[{ setAt 50 100 "̸" with ends := #[0], width := 0 }, setAt 50 100 "="], "≠"),
    ("letters set again to look bold count once", #[setAt 50 100 "bold", setAt 50.3 100 "bold", setAt 50.6 100 "bold"], "bold"),
    ("parts of large braces are left out", #[setAt 50 100 ""], ""),
    ("the lines of a program stay apart", #[code 100 "let x := 1", code 112 "let y := 2"], "let x := 1\nlet y := 2"),
    ("text can go up the page", #[up 50 300 "axis", up 50 277 "label"], "axis label"),
    ("a reference goes on while its lines are further in", setReference 100 ["Adams, J. 2019, A paper on the stars and on", "everything around them, Science,", "5, 17"] ++
      setReference 136 ["Baker, C. and Cole, D. 2021, One on planets,", "Nature, 3, 14."] ++ setReference 160 ["Dean, E. 2022, Science, 6, 2"] ++
      setReference 172 ["Evans, F. 2020, This has a title that ends", "where the column does, as many of them do"],
      "Adams, J. 2019, A paper on the stars and on everything around them, Science, 5, 17\nBaker, C. and Cole, D. 2021, One on planets, Nature, 3, 14.\n" ++
        "Dean, E. 2022, Science, 6, 2\nEvans, F. 2020, This has a title that ends where the column does, as many of them do"),
    ("labels that are not all as wide end one, too", setReference 100 ["[9] J. Adams. A paper on the stars and all", "that is around them. 2019."] 44 ++
      setReference 124 ["[10] C. Baker. One on planets and how they", "came to be. Nature, 2021, and in a book on"] 39 ++ setReference 148 ["[11] D. Cole. Another one about planets and", "moons. 2022."] 39,
      "[9] J. Adams. A paper on the stars and all that is around them. 2019.\n[10] C. Baker. One on planets and how they came to be. Nature, 2021, and in a book on\n" ++
        "[11] D. Cole. Another one about planets and moons. 2022."),
    ("text before such a list is still a paragraph", setLines 50 64 ["We are grateful to all of the people who have", "helped us with this paper and who have read", "it before."] ++
      setReference 100 ["Adams, J. 2019, A paper on the stars and on", "everything around them, 5, 17"] ++ setReference 124 ["Baker, C. and Cole, D. 2021, One on planets,", "Nature, 3, 14."],
      "We are grateful to all of the people who have helped us with this paper and who have read it before.\n" ++
        "Adams, J. 2019, A paper on the stars and on everything around them, 5, 17\nBaker, C. and Cole, D. 2021, One on planets, Nature, 3, 14."),
    ("a list has a line for each entry", #[setAt 50 100 "• first", setAt 50 112 "• second"], "• first\n• second"),
    ("also with numbers", #[setAt 50 100 "1. first", setAt 50 112 "2. second"], "1. first\n2. second"),
    ("Hebrew is read from the right, but not all of it", setFromRight 50 100 hebrew, hebrewText),
    ("also with brackets as they are typed", setFromRight 50 100 hebrew (areShown := false), hebrewText),
    ("and from right to left in the file", (hebrew.zipIdx.map fun (line, index) => setBackwards 250 (100 + 12 * index.toFloat) line).toArray.flatten, hebrewText),
    ("the others can have it inside", #[setAt 50 100 (shown false "The greeting שלום (peace) is as old as בית, the house.")],
      "The greeting שלום (peace) is as old as בית, the house."),
    ("stops tell how a line is read", #[setAt 50 100 (shown false "Some Hebrew: בראשית ברא אלהים in the middle.")] ++
        setFromRight 50 130 ["בראשית ברא אלהים את השמים ואת הארץ"],
      "Some Hebrew: בראשית ברא אלהים in the middle.\nבראשית ברא אלהים את השמים ואת הארץ"),
    ("points stay with their letters", #[setAt 50 100 (shown true "בְּרֵאשִׁית בָּרָא")], "בְּרֵאשִׁית בָּרָא"),
    ("some Persian letters do not join", #[setAt 50 100 (shown true "کتاب‌ها را می‌خواند")], "کتاب‌ها را می‌خواند"),
    ("what is from one year to another starts with the first", #[setAt 50 100 "دولوملا (1932-1858) وه"], "هو (1858-1932) المولود"),
    ("also if Unicode's algorithm was not used", #[setAt 50 100 "دولوملا (1858-1932) وه"], "هو (1858-1932) المولود"),
    ("tall letters move lines apart", setFromRight 50 100 ["قرأ الناس في المكتبة كتبا كثيرة من كل بلد", "ومن كل زمان ولغة وعلم وفن معروف لدى",
        "الناس في المدينة وخارجها، ثم خرجوا كلهم", "إلى بيوتهم."] (drops := [17, 13, 19]),
      "قرأ الناس في المكتبة كتبا كثيرة من كل بلد ومن كل زمان ولغة وعلم وفن معروف لدى الناس في المدينة وخارجها، ثم خرجوا كلهم إلى بيوتهم.")]
  for (name, spans, expected) in cases do expect name (copyAll spans) expected
  -- Foreign words, numbers and brackets can be anywhere in Hebrew and Arabic.
  for round in [0:300] do
    let isArabic := (← random 0 1) == 1
    let words := if isArabic then #["كتاب", "في", "مكتبة", "إلى", "وُلِدَ"] else #["שלום", "ספר", "בית", "את", "וגם", "הָעוֹלָם"]
    let mut text ← pick words
    for _ in [0:← random 2 6] do
      let foreign ← pick (#["TeX", "Hello, world", "x = 1", "1250", "3.14", "17:30", "50%", "C++", "(a)"] ++
        -- Nobody can tell how a date was typed that Unicode's algorithm turns around.
        if isArabic then #[] else #["2026-12-22"])
      let word ← pick words
      let mark ← pick #["", "", ",", ".", ":", "!"]
      let (opening, closing) ← pick #[("", ""), ("", ""), ("(", ")"), ("[", "]"), ("\"", "\"")]
      text := s!"{text} {opening}{if (← random 0 1) == 0 then foreign else word}{closing}{mark} {word}"
    expect s!"mixed text is read as it was written {round}" (copyAll #[setAt 50 100 (shown true text)]) text

/-- The point of the page that is a share of the way through a character of a line. -/
def pointIn (line : TextLine) (piece : TextPiece) (index : Nat) (share : Float) : Float × Float :=
  let (start, stop) := (piece.edges[index]!, piece.edges[index + 1]!)
  let (x, y) := (start + share * (stop - start), piece.rise + 0.2 * piece.size)
  let { a, b, c, d, e, f } := line.place
  (x * a + y * c + e, x * b + y * d + f)

/-- Points on a page, and the text at them. -/
def pointingTests : Check Unit := do
  for round in [0:60] do
    let left := (← random 20 200).toFloat
    let width := (← random 210 300).toFloat
    let text := PageText.ofSpans (setLines left 100 wordy width ++ #[setAt left 170 "x", setAt (left + 4.6) 166 "2" 7] ++ setLines left 200 wordy width 12 ++
      setFromRight left 300 hebrew (width + 30) ++ setInitial left 400 "T" begun 2 width ++ setInitial left 500 "T" begun 3 width)
    let letters := text.text.toList.toArray
    for line in text.lines do
      for piece in line.pieces do
        for index in [0:piece.length] do
          let (first, second) := (pointIn line piece index 0.2, pointIn line piece index 0.8)
          let position := piece.start + index
          let found := (text.positionAt first.1 first.2, text.positionAt second.1 second.2)
          check s!"a point leads to the letter there {round}" (found == (position, position + 1)) fun _ =>
            s!"{letters[position]!} at {position}: {found}"
          check "where there is text" (text.isAt first.1 first.2)
  let text := PageText.ofSpans (setLines 50 100 wordy)
  expect "beside a line is its end" (text.positionAt 400 101, text.positionAt 0 113) (43, 44)
  expect "below everything is the end" (text.positionAt 60 500) (text.positionAt 60 125)
  check "there is no text beside it" (!text.isAt 400 101 && !text.isAt 100 60)
  let around (find : String) (within : Nat) : String :=
    let start := ((text.text.splitOn find).headD "").length + within
    let (start, stop) := text.wordAround start
    copy text start stop
  expect "a word is found from any of its letters" ((List.range 4).map (around "long" ·)) ["long", "long", "long", "long"]
  expect "also one that goes on in the next line" (around "be-" 1, around "graph" 3) ("because", "paragraph")
  expect "parts of a compound word are words" (around "well-known" 6) "known"
  let two := PageText.ofSpans (setLines 50 100 wordy ++ setLines 50 136 ["Another one."])
  let paragraph (position : Nat) : String := let (start, stop) := two.paragraphAround position; copy two start stop
  expect "a paragraph is all of its lines" (paragraph 0, paragraph 50, paragraph two.length) (wordyText, wordyText, "Another one.")
  let word := PageText.ofSpans #[setAt 50 100 "don’t pay 3.14 now"]
  expect "an apostrophe is part of a word, and a point of a number"
    ([1, 3, 11].map fun position => let (start, stop) := word.wordAround position; copy word start stop) ["don’t", "don’t", "3.14"]
  let line := PageText.ofSpans #[setAt 50 100 "ab", setAt 70 100 "c"]
  expect "an outline goes around the letters" (line.outline #[(0, 1)]) "M5000 10250L5520 10250L5520 9200L5000 9200Z"
  expect "there is none around nothing" (line.outline #[(1, 1)], line.outline #[(9, 12)]) ("", "")
  let several := PageText.ofSpans (setLines 50 100 wordy)
  let ranges := #[(0, 5), (6, 11), (40, 50), (60, 70), (90, 200)]
  expect "several outlines are those of each" (several.outline ranges) (String.join (ranges.map fun range => several.outline #[range]).toList)
  let started := PageText.ofSpans (setInitial 50 100 "T" begun)
  let heights (start stop : Nat) : List Float := (started.boxes #[(start, stop)]).toList.map fun box =>
    ((box.map (·.2)).foldl max 0 - (box.map (·.2)).foldl min 1000).round
  expect "a large first letter has an outline of its own" (heights 0 3, heights 1 3) ([26, 12], [12])
  expect "right below it is the next line" (started.positionAt 51 110, started.positionAt 51 117) (0, (begun.take 2).foldl (· + ·.length + 1) 1)
  let mixed := PageText.ofSpans #[setAt 50 100 (shown true "אבג 1250 דהו")]
  let boxesOf (words : String) : Nat := (mixed.boxes #[(0, words.length)]).size
  expect "what is read from two sides can have two outlines" (boxesOf "אבג", boxesOf "אבג 125", boxesOf "אבג 1250", boxesOf "אבג 1250 ד") (1, 2, 1, 1)

end WebTests

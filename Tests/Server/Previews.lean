import Net.CommandName
import Net.Preview
import Tests.Server.Check

/-! Tests of which places the server asks for while people type, and with which text, and of what a browser gets to see then. -/

namespace Tests.Server

open Collab Net

private def insert (position : Nat) (text : String) : Op := [.retain position, .insert text]

/-- A text after some edits, each made a second after the one before, and each in the session of someone. What comes at once has
none. -/
private def typed (edits : List (SessionId × Op)) (text : String := "".pushn 'x' 100) (start : Time := 1000) : Document :=
  edits.zipIdx.foldl (init := .ofText (.ofString text)) fun document ((session, op), index) =>
    (document.submit { author := "", session, time := start + 1000 * index } document.revision op).1

/-- What Ada alone has typed. -/
private def written (edits : List Op) (start : Time := 1000) : Document := typed (edits.map ("ada", ·)) (start := start)

/-- A PDF that was made from `main.tex` and `chapter.tex` as they were at first. -/
private def preview : Preview := {
  pass := some 1, pdf := "1.pdf", isDraft := false, flaws := 0
  files := .ofList ([("main", "main.tex"), ("chapter", "chapter.tex")].map fun (doc, path) =>
    (doc, { path, made := { revision := 0 } })) }

/-- Long after the last edit. -/
private def later : Time := 100000

private def _root_.Net.Preview.placesIn (preview : Preview) (documents : List (DocId × Document))
    (isRead : String → Bool := fun _ => true) (now : Time := later) : Option (List (String × Nat)) :=
  (preview.change? documents.toArray isRead now).1.map fun change => change.places.map fun { path, position } => (path, position)

/-- What there is while an order for some documents is under way. -/
private def _root_.Net.Preview.asking (preview : Preview) (documents : List (DocId × Document)) (now : Time := later) : Preview :=
  match (preview.change? documents.toArray (fun _ => true) now).1 with
  | some change => preview.start (preview.order.elim 1 (·.number + 1)) change 100
  | none => preview

/-- What comes after it. -/
private def _root_.Net.Preview.asked (preview : Preview) (documents : List (DocId × Document)) (hasErrors : Bool := false)
    (now : Time := later) : Preview :=
  let asking := preview.asking documents now
  (if hasErrors then asking.flaw (asking.order.elim 0 (·.number)) 1 200 else asking).finish false 200

def previews : Checks Unit := do
  let one := insert 10 "a"
  let two := insert 11 "b"
  let far := insert 50 "c"
  let both := [("main", written [one]), ("chapter", written [one, two] (start := 5000))]
  let cases : List (String × Option (List (String × Nat)) × Option (List (String × Nat))) := [
    ("without changes there is nothing to ask for", preview.placesIn [("main", written [])], none),
    ("a letter is a place", preview.placesIn [("main", written [one])], some [("main.tex", 10)]),
    ("some in a row have the last and the first of them", preview.placesIn [("main", written [one, two])],
      some [("main.tex", 10), ("main.tex", 11)]),
    ("what was deleted leaves one", preview.placesIn [("main", written [[.retain 30, .delete 5]])], some [("main.tex", 30)]),
    ("places are in the order of the text", preview.placesIn [("main", written [far, one])],
      some [("main.tex", 10), ("main.tex", 51)]),
    ("a long text has more of them", preview.placesIn [("main", written [insert 10 ("".pushn 'y' 5000)])],
      some [("main.tex", 10), ("main.tex", 2010), ("main.tex", 4010), ("main.tex", 5009)]),
    ("only one file is asked for at a time, the one that has waited for longest", preview.placesIn both, some [("main.tex", 10)]),
    ("then the other one", (preview.asked both).placesIn both, some [("chapter.tex", 10), ("chapter.tex", 11)]),
    ("even if the first has errors", (preview.asked both (hasErrors := true)).placesIn both,
      some [("chapter.tex", 10), ("chapter.tex", 11)]),
    ("a file that the document does not read has none", preview.placesIn [("main", written [one])] (· == "chapter.tex"), none),
    ("nor has a new one", preview.placesIn [("other", written [one])], none),
    ("nothing is asked for twice", (preview.asked [("main", written [one])]).placesIn [("main", written [one])], none),
    ("only what is new", (preview.asked [("main", written [far])]).placesIn [("main", written [far, one])],
      some [("main.tex", 10)]),
    ("not even what had errors", (preview.asked [("main", written [far])] (hasErrors := true)).placesIn [("main", written [far])],
      none),
    ("but with the next change that comes again",
      (preview.asked [("main", written [far])] (hasErrors := true)).placesIn [("main", written [far, one])],
      some [("main.tex", 10), ("main.tex", 51)])]
  for (name, found, expected) in cases do checkEq name found expected
  let suggested := ((written []).submit { author := "ada", session := "", time := 0 } 0 [.retain 100]
    (.made (.suggest "s1" false [])) |>.1)
  checkEq "what somebody only suggests changes no page" (preview.placesIn [("main", suggested)]) none
  checkEq "so no PDF has to wait for that" ((preview.change? #[("main", written [one]), ("chapter", suggested)] (fun _ => true) 0).1.map
    fun change => change.others.map (·.2.2)) (some #[[]])
  checkEq "and no pass starts for it" (preview.hasNews #[("main", suggested)] (fun _ => true) fun _ => true) false
  let many := (List.range 50).map fun index => insert (2 * index) "z"
  checkEq "there are never too many" ((preview.placesIn [("main", written many)]).map (·.length)) (some 16)

  -- Ada types near the start of a file, and Ben further on.
  let pair (more : List (SessionId × Op) := []) := [("main", typed ([("ada", one), ("ben", far)] ++ more))]
  let places (preview : Preview) (documents : List (DocId × Document)) := (preview.placesIn documents).map (·.map (·.2))
  let first := preview.asked (pair) (hasErrors := true)
  let second := first.asked (pair) (hasErrors := true)
  let third := second.asked (pair)
  let push := [("main", typed [("ada", one), ("", far)])]
  let beside := pair [("ada", insert 51 "d")]
  let begun := preview.asked [("main", typed [("ada", one)])] (hasErrors := true)
  let people : List (String × Option (List Nat) × Option (List Nat)) := [
    ("the first order is for everyone", places preview (pair), some [10, 50]),
    ("after errors, there is one for each of them", places first (pair), some [10]),
    ("which lacks what the others have typed", places second (pair), some [49]),
    ("whoever has errors gets no more until they type on", places third (pair), none),
    ("whoever has none goes on", places third (pair [("ben", insert 52 "d")]), some [51]),
    ("then there are two orders again", places third (pair [("ada", two)]), some [10, 11]),
    ("whoever types beside something that is left out waits for that", places (first.asked beside) beside, some [50]),
    ("until it is there", places ((first.asked beside).asked beside) beside, some [51]),
    ("if all have errors, there is no more for anybody", places (second.asked (pair) (hasErrors := true)) (pair), none),
    ("unless nobody has tried all of it together", places (begun.asked (pair) (hasErrors := true)) (pair), some [10, 50]),
    ("what comes at once is in all of them, and has the first one", places preview push, some [49]),
    ("also if there are errors", places (preview.asked push (hasErrors := true)) push, some [10, 50])]
  for (name, found, expected) in people do checkEq name found expected
  checkEq "for which they have to rest"
    ((begun.asked (pair) (hasErrors := true)).change? (pair).toArray (fun _ => true) 2100 |>.map (·.isSome) id) (false, some 2500)
  -- Ada types a letter, and then a command further on that is not complete.
  let command (more : List Op := []) := [("main", written (one :: ("\\emph{".toList.zipIdx.map fun (char, index) =>
    insert (51 + index) char.toString) ++ more))]
  let stuck := preview.asked command (hasErrors := true)
  let parts : List (String × Option (List Nat) × Option (List Nat)) := [
    ("after errors, there is an order without the command that has them", places stuck command, some [10]),
    ("and no other one", places (stuck.asked command) command, none),
    ("also if that has errors, too", places (stuck.asked command (hasErrors := true)) command, none),
    ("whoever goes on with the command gets another try", places (stuck.asked command) (command [insert 57 "a"]), some [51, 57]),
    ("whoever goes on somewhere else sees that", places (stuck.asked command) (command [insert 20 "a"]), some [20]),
    ("and nobody tries the command once more for it",
      places ((stuck.asked command).asked (command [insert 20 "a"])) (command [insert 20 "a"]), none),
    ("whoever completes it sees all of it", places (stuck.asked command) (command [insert 57 "a}"]), some [51, 58]),
    ("and is like anybody else then", places ((stuck.asked command).asked (command [insert 57 "a}"]))
      (command [insert 57 "a}", insert 20 "a"]), some [20])]
  for (name, found, expected) in parts do checkEq name found expected
  let whole : Std.HashMap DocId PageText := .ofList [("main", { path := "main.tex", made := { revision := 2 } })]
  let stumblers : List (String × Preview × List (DocId × Document) × List (SessionId × Time)) := [
    ("nobody stumbles if there are no errors", preview.asked (pair), pair, []),
    ("whoever has made them does", third, pair, [("ada", 1000)]),
    ("since their last edit", third, pair [("ben", one), ("ada", one)], [("ada", 4000)]),
    ("wherever that is", third, pair ++ [("chapter", written [one] (start := 9000))], [("ada", 9000)]),
    ("until a whole pass has had that", third.miss whole, pair, []),
    ("what has come at once has rested at once", preview.asked push (hasErrors := true), push, [("", 0)])]
  for (name, preview, documents, expected) in stumblers do
    checkEq name (preview.stumblers documents.toArray fun _ => true) expected

  -- A pass while they type. Ada has made errors in the third one, and Ben has not.
  let without (preview : Preview) (documents : List (DocId × Document)) (rested : List SessionId := [])
      (isShown : String → Bool := fun _ => true) : List Revision :=
    ((preview.leftOut documents.toArray isShown rested).getD "main" []).map (·.revision)
  let passes : List (String × List Revision × List Revision) := [
    ("a pass does without everything that is on no page yet", without preview (pair), [1, 2]),
    ("so it only lacks what has errors", without third (pair), [1]),
    ("also what has been typed since", without third (pair [("ada", two), ("ben", insert 53 "d")]), [1, 3, 4]),
    ("whoever has rested gets everything in", without third (pair [("ada", two), ("ben", insert 53 "d")]) ["ada"], [4]),
    ("together with what they have typed beside", without preview beside ["ada"], []),
    ("but not the other way round", without preview beside ["ben"], [1, 3]),
    ("what comes at once is in each of them", without preview push, [1]),
    ("so is what has been seen on the pages of an earlier PDF",
      without (({ preview with pass := some 2 } : Preview).after third) (pair), [1]),
    ("and all of a file that is on no page", without preview (pair) [] (· != "main.tex"), [])]
  for (name, found, expected) in passes do checkEq name found expected
  let hasNews (preview : Preview) (documents : List (DocId × Document)) (isShown : String → Bool := fun _ => true)
      (isRead : String → Bool := fun _ => true) : Bool := preview.hasNews documents.toArray isRead isShown
  let missed := third.miss whole
  let part := { third with pass := some 2, files := third.files.modify "main" fun page => { page with made := page.shown } }
  let news : List (String × Bool × Bool) := [
    ("before there is something on a page, such a pass has nothing new", hasNews preview (pair), false),
    ("then it has", hasNews third (pair), true),
    ("unless there was one with that", hasNews missed (pair), false),
    ("what comes at once is new, too", hasNews preview push, true),
    ("and so is a file that is on no page", hasNews preview (pair) (· != "main.tex"), true),
    ("if it is read", hasNews preview (pair) (· != "main.tex") (· != "main.tex"), false),
    ("a pass that has made no PDF has had more than that", missed.isBehindPasses, true),
    ("also more than the next PDF that does without the errors", (part.after missed).isBehindPasses, true),
    ("but not more than one with everything", ({ preview with files := whole }.after missed).isBehindPasses, false)]
  for (name, found, expected) in news do checkEq name found expected

  -- Ada types a command, and before that a letter somewhere else.
  let letters (text : String) : List Op := text.toList.zipIdx.map fun (char, index) => insert (51 + index) char.toString
  let command (text : String) := [("main", written (one :: letters text))]
  let last (text : String) : Time := 1000 * (text.length + 1)
  let asks (text : String) (wait : Nat) := (preview.change? (command text).toArray (fun _ => true) (last text + wait))
  let names : List (String × String × Nat × Option (List Nat) × Option Nat) := [
    ("a name waits until it is complete", "\\em", 100, some [10], some 400),
    ("but not for long", "\\em", 500, some [10, 51, 53], none),
    ("then all of it comes at once", "\\emph{", 0, some [10, 51, 56], none),
    ("also an environment's", "\\begin{it", 499, some [10], some 1),
    ("with its closing brace", "\\begin{it}", 0, some [10, 51, 60], none)]
  for (name, text, wait, expected, due) in names do
    let (change?, due?) := asks text wait
    checkEq name (change?.map (·.places.map (·.position)), due?) (expected, due.map (last text + wait + ·))
  let around : List (String × Option (Nat × Nat)) := [
    ("a \\sec|tion b", some (3, 10)), ("a \\|", some (3, 3)), ("\\make@|letter", some (1, 12)), ("a \\section |b", none),
    ("a b|", none), ("a \\\\new|", none), ("a \\\\\\new|", some (5, 8)), ("\\begin{it|em}", some (1, 11)),
    ("\\begin{align*|", some (1, 13)), ("\\end{|", some (1, 5)), ("\\begin{it}|", none), ("\\emph{it|", none),
    ("\\\\begin{it|", none), ("\\begin{a b|", none)]
  for (text, expected) in around do
    let place := (text.splitOn "|").head!.length
    let name? := CommandName.around? (.ofString (text.replace "|" "")) place
    checkEq s!"the name in {text}" (name?.map fun span => (span.start, span.stop)) expected

  -- Ada types something letter by letter, where the `|` is.
  let typing (text letters : String) : Text × List Placed :=
    let place := (text.splitOn "|").head!.length
    let document := typed (text := text.replace "|" "") <| letters.toList.zipIdx.map fun (char, index) =>
      ("ada", insert (place + index) char.toString)
    (document.text, placed (document.between 0 document.revision))
  let waiting : List (String × String × String × String) := [
    ("the name of a command waits", "a | b", "x\\mathbf", "\\mathbf"), ("until something follows it", "a | b", "x\\mathbf{", ""),
    ("what opens a formula right before it waits along", "a | b", "x $\\mathbf", "$\\mathbf"),
    ("so does an exponent", "$a|$", "x^\\math", "^\\math"), ("a sign in a formula does not", "$a|$", "+\\alpha", ""),
    ("nor in one with an environment", "\\begin{align}\n a &= | \n\\end{align}", "\\mu", ""),
    ("but on the way to it", "$a|$", "+\\alph", "\\alph"), ("and in text", "$a$ |", "\\mu", "\\mu")]
  for (name, text, letters, expected) in waiting do
    let (text, edits) := typing text letters
    checkEq name ((CommandName.firstEdit? text edits).elim "" fun first => (letters.drop (first - 1)).copy) expected
  let blamed : List (String × String × String × String) := [
    ("a group that is open has the error", "a | b", "x \\emph{y z", "\\emph{y z"),
    ("so has a formula", "a | b", "x $a+\\mu", "$a+\\mu"),
    ("or a command that lacks an argument", "$|$", "x\\frac{a}", "\\frac{a}"),
    ("not one that is complete", "a | b", "\\emph{x} {y", "{y"),
    ("if all of them are, it is the last one", "a | b", "x \\emph{y} \\foo{z}{z} u", "\\foo{z}{z} u"),
    ("which can be a sign", "a | b", "x a_1", "_1"), ("letters have no errors", "a | b", "plain", ""),
    ("nor has what was there before", "\\emph{a | b}", "x y", ""),
    ("it can go over some lines", "a | b", "x\n{\\bf y\nz", "{\\bf y\nz")]
  for (name, text, letters, expected) in blamed do
    let (text, edits) := typing text letters
    let suspects := CommandName.suspects text edits
    checkEq name (.ofList <| letters.toList.zipIdx.filterMap fun (char, index) =>
      if suspects.contains (index + 1) then some char else none) expected

  -- A PDF that comes after people have seen Ada's letter on a page, but was made before that.
  let docs := [("main", written [one])]
  let page : FreshPage := { pass := 1, number := 1, newer := #[{ doc := "main", revision := 1 }], build := "" }
  let next : Preview := ({ preview with pass := some 2, pdf := "2.pdf" }).after (preview.asked docs)
  let broken := next.asked docs (hasErrors := true)
  let asking := next.asking docs
  let losses : List (String × Preview × Bool) := [
    ("a PDF lacks what a page shows that is newer", next, true),
    ("also while someone looks for that", asking, true),
    ("until it has a page of its own for that", asking.free false 150, false),
    ("without errors", broken, true),
    ("and in time", asking.free true 150, true),
    ("no matter what comes of other files", broken.asked (docs ++ [("chapter", written [one])]), true),
    ("a later PDF has it, too", { next with files := .ofList [("main", { path := "main.tex", made := { revision := 1 } })] },
      false),
    ("nobody misses what nobody has seen", preview, false)]
  for (name, preview, expected) in losses do checkEq name (preview.lacks #[page]) expected
  checkEq "nobody has to wait for what has been asked for, whatever came of it"
    ([next, broken, next.asked [("chapter", written [one])]].map (·.awaits #[page])) [true, false, true]
  checkEq "what people have seen comes before everything else, with nothing that is newer"
    (places next [("main", typed [("ada", one), ("ada", far), ("ben", two)])]) (some [10])

  let mended := (broken.asked [("chapter", written [one])]).asked [("main", written [one, two])]
  checkEq "a page is missing until its text is mended"
    ([next, broken, broken.asked [("chapter", written [one])], mended].map (·.broken)) [none, some 200, some 200, none]
  let flawed := (asking.free false 150).flaw 1 2 170
  checkEq "also if the errors come after the pages with the places" ([flawed, flawed.finish false 200].map (·.broken))
    [some 170, some 170]
  let late := ((preview.asking docs).free false 150).flaw 1 2 170
  checkEq "then, too, it is clear whose they are" (late.stumblers docs.toArray fun _ => true) [("ada", 1000)]
  checkEq "but not if they come from an older order" ((asking.free false 150).flaw 0 2 170).broken none
  let pages (length : Nat) (pass : Option Nat := some 2) : Preview := { preview with pass, length }
  let added := { preview with length := 3, broken := some 200 }.add 1 { page with number := 4 } 300
  checkEq "a pass that has only gone over the end again has as many pages as were there"
    ([pages 7, pages 0].map fun next => (next.after added).length) [7, 4]
  checkEq "a page is still missing then, if there are pages"
    ([pages 7, pages 7 none].map fun next => (next.after added).broken) [some 200, none]

  let made (number : Nat) (hasMore : Bool := false) (build : String := toString number) : FreshPage :=
    { pass := 1, number, newer := #[{ doc := "main", revision := 1, isThere := true }], hasMore, build }
  let asking := preview.asking docs
  let looking := (asking.add 1 (made 2) 110).add 1 (made 3 (hasMore := true)) 120
  let free := looking.free false 130
  let two' := free.add 1 (made 4 (hasMore := true)) 180
  let blocked := (looking.flaw 1 4 125).finish false 130
  let shown : List (String × Preview × List String) := [
    ("a page waits for the next one if that changes with it", free, ["2"]),
    ("until that is there", free.add 1 (made 4) 140, ["2", "3", "4"]),
    ("no matter which others come", (free.add 1 (made 1) 140).add 1 (made 5) 150, ["1", "2", "5"]),
    ("also if the next one waits, too", two', ["2"]),
    ("then all of them come at once", two'.add 1 (made 5) 190, ["2", "3", "4", "5"]),
    ("one before it that fits them waits, too", free.add 1 (made 2 (build := "2a")) 140, ["2"]),
    ("a page waits for 100 ms", free.release 229, ["2"]),
    ("and no longer", free.release 230, ["2", "3"]),
    ("then what is there of the next ones comes along", two'.release 230, ["2", "3", "4"]),
    ("a newer one in its place has no more time", (free.add 2 (made 3 (hasMore := true) "3a") 200).release 230, ["2", "3a"]),
    ("one that comes later has its own", (free.add 1 (made 5 (hasMore := true)) 180).release 230, ["2", "3"]),
    ("the time only counts from when each place has its page", looking.release 5000, ["2"]),
    ("or when the engine gives up", (looking.free true 5000).release 5100, ["2", "3"]),
    ("if nothing more comes, no page waits", free.finish false 140, ["2", "3"]),
    ("unless the next one has errors", blocked.release 5000, ["2"]),
    ("or one after that", ((two'.flaw 1 5 185).finish false 190).release 5000, ["2"]),
    ("then one before them waits, too", (blocked.add 2 (made 2 (hasMore := true) "2a") 200).release 5000, ["2"]),
    ("until that is made without errors", blocked.add 2 (made 4) 5000, ["2", "3", "4"]),
    ("or nothing moves on to it any more", blocked.add 2 (made 3 (build := "3a")) 5000, ["2", "3a"]),
    ("errors on other pages do not matter", (looking.flaw 1 5 125).finish false 130, ["2", "3"])]
  for (name, preview, expected) in shown do checkEq name (preview.pages.toList.map (·.build)).mergeSort expected

  -- A line has moved on, and nothing that somebody has typed is on the page that it was on.
  let left (number : Nat) (build : String := toString number) : FreshPage :=
    { made number (hasMore := true) build with newer := #[] }
  let waiting := (asking.add 1 (left 3) 110).free false 130
  let both := (waiting.asking [("main", written [one, two])]).add 2 (left 4) 700
  let given := (waiting.add 2 (made 3 (hasMore := true) "3a") 200).release 300
  let moves : List (String × Preview × List String) := [
    ("a page that only lacks something waits for the next one", waiting.release 5000, []),
    ("until that is there", waiting.add 1 (made 4) 5000, ["3", "4"]),
    ("which people then wait for", (both.free false 800).release 899, []),
    ("so that both of them come soon", (both.free false 800).release 900, ["3", "4"]),
    ("a newer one with something new does not wait like that", given, ["3a"]),
    ("nor does the next one, whose first line is gone by then", given.add 2 (left 4) 400, ["3a", "4"]),
    ("but once that is there, the next one does", ((given.add 2 (left 4) 400).add 3 (left 4 "4a") 600).release 5000, ["3a", "4"]),
    ("if nothing more comes, it does not wait either", waiting.finish false 140, ["3"]),
    ("unless a whole pass has begun", (waiting.finish false 140 (isCompiling := true)).release 5000, [])]
  for (name, preview, expected) in moves do checkEq name (preview.pages.toList.map (·.build)).mergeSort expected
  let pushed := (asking.add 1 (made 3 (hasMore := true)) 120).free false 130
  let debts : List (String × Preview × Option Nat) := [
    ("if a line moves on from where somebody types, the next order waits for the page with it", pushed, some 190),
    ("whether the one before waits for that or not", pushed.release 230, some 190),
    ("it goes once that is there", (pushed.release 230).add 1 (made 4) 240, none),
    ("although there may be more", (pushed.release 230).add 1 (left 4) 240, none),
    ("or has errors", pushed.flaw 1 4 150, none), ("or if nothing more comes", pushed.finish false 150, none),
    ("no order waits for a page that lacks nothing on the screen", waiting, none)]
  for (name, preview, expected) in debts do checkEq name preview.debt? expected

  let asking := next.asking docs
  let edit : NewEdit := { doc := "main", revision := 1 }
  let three := { made 3 (hasMore := true) with pass := 2, newer := #[{ edit with isThere := true }] }
  let moved := (asking.add 1 three 120).free false 130
  checkEq "a PDF also lacks what is on a page that waits" ([moved, moved.release 230].map (·.lacks #[page])) [true, false]
  let ready : List (String × Preview × Array FreshPage × Bool) := [
    ("people hear of a PDF at once if they have seen nothing that is newer", next, #[], true),
    ("otherwise there is an order for that first", next, #[page], false),
    ("which can take a while", asking, #[page], false),
    ("until it has all pages with places", asking.free false 150, #[page], true),
    ("no matter if there is the next one by then", (asking.free false 150).asking [("main", written [one, far])], #[page], true),
    ("or if there are errors", (asking.flaw 1 2 140).free false 150, #[page], true),
    ("but not while a page waits for the next one", moved, #[page], false),
    ("which it only does for a moment", moved.release 230, #[page], true)]
  for (name, preview, pages, expected) in ready do checkEq name (preview.isReady pages) expected
  let sure := #[{ edit with isCertain := true }]
  let certain := (preview.asking [("main", written [one, far])]).add 1 { made 3 with newer := sure } 120
  checkEq "what is on a page for certain is not asked for again, even if there are errors on another one"
    (places ((certain.flaw 1 4 130).finish false 140) [("main", written [one, far, insert 52 "d"])]) (some [50, 52])

  -- The text has two lines, and Ada's half of a command is in the first one.
  let lines := typed [("ada", insert 2 "\\"), ("ben", insert 7 "b")] "one\ntwo\n"
  let version : Compiler.Version := { name := "main", text := { revision := 2, lacks := [1] }, missing := .pure (insert 2 "\\") }
  let read (position : Nat) (name : String := "main.tex") : Pdf.Sources := {
    files := #[{ name, lists := #[1, 4] }]
    pages := #[Pdf.Sources.write #[{ first := 0, count := 3, place? := some { file := 0, position } }]] }
  let told := identify (read 4) fun path => if path == "main.tex" then some version else none
  checkEq "places on a page are where people have that text" (told.files, told.pages.toList.map (·.bytes.toList))
    (#[{ name := "main", revision := 2, lists := #[1, 5] }], (read 5).pages.toList.map (·.bytes.toList))
  checkEq "also if they are on both sides of what was left out"
    ((identify (read 0) fun _ => some version).pages.toList.map (·.foldl (init := []) fun all stretch => all ++ [stretch.place?]))
    [[some { file := 0, position := 0 }, some { file := 0, position := 3 }]]
  checkEq "a file that is not in the project has no name" ((identify (read 4 "plain.tex") fun _ => none).files.map (·.name)) #[""]
  let ask : Ask := { text := { revision := 2, lacks := [1] }, edits := [(2, "ben")] }
  let change : Preview.Change := {
    places := [], texts := #[], file := some ("main", ask), path := "main.tex"
    edits := (placed (((lines.read ask.text 1).map (·.2.2)).getD [])).map (·, 4), others := #[("chapter", "chapter.tex", [3])] }
  checkEq "a page that shows an edit has it for certain" (change.on (some (read 4)))
    #[{ doc := "main", revision := 2, isCertain := true, isThere := true }]
  checkEq "another one may have it" (change.on (some (read 0))) #[{ doc := "main", revision := 2 }]
  checkEq "without places, that goes for all files" (change.on none)
    #[{ doc := "chapter", revision := 3 }, { doc := "main", revision := 2, isThere := true }]
  let gone : Placed := { revision := 2, origin := default, spans := [{ start := 22, stop := 22 }] }
  let deletion : Preview.Change := { change with edits := [(gone, 0)] }
  checkEq "what somebody has deleted is missing on the page with what was around it"
    ([4, 30, 60].map fun place => (deletion.on (some (read place))).map (·.isThere)) [#[true], #[true], #[false]]

end Tests.Server

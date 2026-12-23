import Font.OpenType.Characters

/-!
# Words in scripts without spaces

Lines of Thai, Lao, Burmese and Khmer end between words, and nothing in a text says where these are. ICU finds them with a list of
the words of each language, and this does the same.
-/

namespace Font.OpenType

/-- The words of a language in order, one on each line. All their characters take three bytes. -/
private structure WordList where
  bytes : ByteArray
  /-- Where each word starts. -/
  starts : Array Nat

namespace WordList

private def ofText (text : String) : WordList :=
  let bytes := text.toUTF8
  let starts := bytes.size.fold (init := #[0]) fun i _ starts =>
    if byteAt bytes i == '\n'.toUInt8 then starts.push (i + 1) else starts
  { bytes, starts := starts.pop }
where
  byteAt := Pdf.Syntax.byteAt

variable (list : WordList)

/-- A character of a word, or 0 at its end. -/
private def charAt (word place : Nat) : UInt32 :=
  let start := list.starts[word]! + 3 * place
  let byte (i : Nat) : UInt32 := (list.bytes.get! (start + i)).toUInt32
  if byte 0 == '\n'.val then 0 else (byte 0 &&& 0xF) <<< 12 ||| (byte 1 &&& 0x3F) <<< 6 ||| byte 2 &&& 0x3F

/-- The first of some words whose character at `place` is at least `char`. The words are the same before that. -/
private def firstFrom (place : Nat) (char : UInt32) (low high : Nat) : Nat :=
  if low < high then
    let middle := (low + high) / 2
    if list.charAt middle place < char then firstFrom place char (middle + 1) high else firstFrom place char low middle
  else low
termination_by high - low

/-- Where the words of the list end that a text has from `start` on, the shortest first. Also how many characters the text has
in common with any of the words, and one more if the next one is different in all of them. -/
private def wordEnds (text : Array UInt32) (start stop : Nat) : Array Nat × Nat :=
  go (stop - start) 0 0 list.starts.size #[]
where
  go : (left place low high : Nat) → Array Nat → Array Nat × Nat
    | 0, place, _, _, ends => (ends, place)
    | left + 1, place, low, high, ends =>
      let char := text[start + place]!
      let low := list.firstFrom place char low high
      let high := list.firstFrom place (char + 1) low high
      if low == high then (ends, place + 1)
      else if list.charAt low (place + 1) != 0 then go left (place + 1) low high ends
      else
        let ends := ends.push (start + place + 1)
        if low + 1 == high then (ends, place + 1) else go left (place + 1) (low + 1) high ends

end WordList

/-- What it takes to find words in a script. -/
structure Lexicon where
  private script : Tag
  private words : Thunk WordList
  /-- Whether a word that isn't in the list can begin or end with a character. -/
  private canBegin : UInt32 → Bool
  private canEnd : UInt32 → Bool := fun _ => true
  /-- The shortest text to look for words in. -/
  private minLength : Nat := 4
  /-- Whether words can have the Thai signs for something left out and for a repetition after them. -/
  private hasSigns : Bool := false

namespace Lexicon

private def between (low high char : UInt32) : Bool := low ≤ char && char ≤ high

private def all : List Lexicon := [
  { script := tag "Thai", words := .mk fun _ => .ofText (include_str "words/thai.txt"), minLength := 5, hasSigns := true
    canBegin := fun char => between 0xE01 0xE2E char || between 0xE40 0xE44 char
    canEnd := fun char => char != 0xE31 && !between 0xE40 0xE44 char },
  { script := tag "Laoo", words := .mk fun _ => .ofText (include_str "words/lao.txt")
    canBegin := fun char => between 0xE81 0xEAE char || between 0xEDC 0xEDD char || between 0xEC0 0xEC4 char
    canEnd := fun char => !between 0xEC0 0xEC4 char },
  { script := tag "Mymr", words := .mk fun _ => .ofText (include_str "words/burmese.txt"), canBegin := between 0x1000 0x102A },
  { script := tag "Khmr", words := .mk fun _ => .ofText (include_str "words/khmer.txt"), canBegin := between 0x1780 0x17B3
    canEnd := (· != 0x17D2) }]

/-- The words of a script, if there is a list of them. -/
def ofScript? (script : Tag) : Option Lexicon := all.find? (·.script == script)

variable (lexicon : Lexicon) (text : Array UInt32) (stop : Nat)

/-- Where the words from the list end that start at `start`, the longest first. -/
private def endsFrom (start : Nat) : List Nat := (lexicon.words.get.wordEnds text start stop).1.toListRev

/-- Where the word from the list ends that starts at `start`, if there is one. Of several, the longest that two others follow is
the best. If there is none like that, the shortest that another one follows is. -/
private def wordEnd? (start : Nat) : Option Nat :=
  match lexicon.endsFrom text stop start with
  | [] => none
  | longest :: shorter => if shorter.isEmpty || longest == stop then some longest else choose longest (longest :: shorter)
where
  choose (best : Nat) : List Nat → Nat
    | [] => best
    | place :: rest =>
      let next := lexicon.endsFrom text stop place
      if next.isEmpty then choose best rest
      else if next.head? == some stop || next.any fun place => !(lexicon.endsFrom text stop place).isEmpty then place
      else choose place rest

/-- Goes on from a place inside of a word that isn't in the list to where one that is may start. -/
private def skipUnknown : (left place : Nat) → Nat
  | 0, place => place
  | left + 1, place =>
    let place := place + 1
    if place < stop && !(lexicon.canEnd text[place - 1]! && lexicon.canBegin text[place]!
        && !(lexicon.endsFrom text stop place).isEmpty) then skipUnknown left place
    else place

/-- Goes on past the marks at a place. -/
private def skipMarks (place : Nat) : Nat :=
  if place < stop then if (traits text[place]!).category.isMark then skipMarks (place + 1) else place else place
termination_by stop - place

/-- Goes on past the signs that belong to the word before them. -/
private def skipSigns (place : Nat) : Nat :=
  if !lexicon.hasSigns || !(lexicon.endsFrom text stop place).isEmpty then place else
  let isAt (place : Nat) (char : UInt32) : Bool := place < stop && text[place]! == char
  let (omission, repetition) := (0xE2F, 0xE46)
  let place := if isAt place omission && !isAt (place - 1) omission && !isAt (place - 1) repetition then place + 1 else place
  if isAt place repetition && !isAt (place - 1) repetition then place + 1 else place

/-- Where the word ends that starts at `start`. A short one takes what follows with it that isn't in the list. -/
private def pieceEnd (start : Nat) : Nat :=
  let place := (lexicon.wordEnd? text stop start).getD start
  let place :=
    if place < stop && place < start + 3 then
      let (next, common) := lexicon.words.get.wordEnds text place stop
      if next.isEmpty && (place == start || common < 3) then lexicon.skipUnknown text stop (stop - place) place else place
    else place
  let place := skipMarks text stop place
  if place < stop then lexicon.skipSigns text stop place else place

/-- Where words of the script end inside of a part of a text that has only its letters and marks. -/
def innerEnds (start : Nat) : List Nat :=
  if stop - start < lexicon.minLength then [] else go (stop - start) start
where
  go : (left start : Nat) → List Nat
    | 0, _ => []
    | left + 1, start =>
      let place := lexicon.pieceEnd text stop start
      if place < stop then place :: go left place else []

end Lexicon

end Font.OpenType

import Biber.Regex

/-!
# Texts in other letters for sorting

With `\\DeclareSortTranslit`, entries are sorted as if some of their texts were written in other letters. Biber knows two
standards for Russian in Latin letters, and turns IAST, which writes Sanskrit in Latin letters, into Devanagari. What the
tables say was found out by looking at what it sorts by.
-/

namespace Biber

/-- A way to write a text in other letters. -/
inductive Transliteration
  /-- Russian by the standard of the Library of Congress. -/
  | alaLc
  /-- Russian by the standard for geographical names. -/
  | bgnPcgn
  /-- Sanskrit in Devanagari. -/
  | devanagari

namespace Transliteration

/-- The way from one script to another, by the names that biblatex has for them. -/
def ofNames? (source target : String) : Option Transliteration :=
  match source, target with
  | "russian", "ala-lc" => some .alaLc
  | "russian", "bgn/pcgn-standard" => some .bgnPcgn
  | "iast", "devanagari" => some .devanagari
  | _, _ => none

private def pairs : List String → List (String × String)
  | source :: target :: rest => (source, target) :: pairs rest
  | _ => []

/-! ## Russian -/

/-- Each letter with what it is in Latin ones. Where the table says nothing else, a capital letter becomes one with small ones. -/
private def latinLetters (text : String) : Std.HashMap Char String :=
  (pairs (text.splitOn " ")).foldl (init := {}) fun letters (letter, latin) =>
    (letters.insertIfNew letter.front latin).insertIfNew (Unicode.upper letter.front).front
      (Unicode.upper latin.front ++ (latin.drop 1).copy)

private def alaLcLetters : Thunk (Std.HashMap Char String) := Thunk.mk fun _ => latinLetters
  "Ц TS Ю IU Я IA Ѣ IE а a б b в v г g д d е e ё ë ж zh з z и i й ĭ к k л l м m н n о o п p р r с s т t у u ф f х kh ц ts ч ch \
   ш sh щ shch ъ ″ ы y ь ′ э ė ю iu я ia і ī ѣ ie ѵ ẏ"

private def bgnPcgnLetters : Thunk (Std.HashMap Char String) := Thunk.mk fun _ => latinLetters
  "а a б b в v г g д d е ye ё yë ж zh з z и i й y к k л l м m н n о o п p р r с s т t у u ф f х kh ц ts ч ch ш sh щ shch \
   ъ '' ы y ь ' э e ю yu я ya"

private def isInWord (c : Char) : Bool := Regex.wordCharacters.get.contains c

private def isConsonant (c : Char) : Bool := isInWord c && !"аеёиоуыэюяйъьАЕЁИОУЫЭЮЯЙЪЬ".contains c

/-- Writes Russian by the standard of the Library of Congress, which leaves out the hard sign at the end of a word. -/
private def toAlaLc : List Char → String
  | [] => ""
  | c :: rest =>
    let isLeftOut := "ъЪ".contains c && !rest.head?.any isInWord
    (if isLeftOut then "" else alaLcLetters.get.getD c c.toString) ++ toAlaLc rest

/-- Writes Russian by the other standard, in which only some `е` start with a `y`. -/
private def toBgnPcgn (before? : Option Char) : List Char → String
  | [] => ""
  | c :: rest =>
    let letters := if "еёЕЁ".contains c && before?.any isConsonant then alaLcLetters else bgnPcgnLetters
    letters.get.getD c c.toString ++ toBgnPcgn (some c) rest

/-! ## Sanskrit -/

private def consonants : Thunk (Std.HashMap String String) := Thunk.mk fun _ => .ofList (pairs
  ("k क kh ख g ग gh घ ṅ ङ c च ch छ j ज jh झ ñ ञ ṭ ट ṭh ठ ḍ ड ḍh ढ ṇ ण t त th थ d द dh ध n न p प ph फ b ब bh भ m म y य r र l ल \
    v व ś श ṣ ष s स h ह".splitOn " "))

/-- Vowels after a consonant. An `a` belongs to the consonant. -/
private def vowelSigns : Thunk (Std.HashMap String String) := Thunk.mk fun _ => (Std.HashMap.ofList (pairs
  ("ā \u093E i \u093F ī \u0940 u \u0941 ū \u0942 ṛ \u0943 ṝ \u0944 ḷ \u0962 ḹ \u0963 e \u0947 ai \u0948 o \u094B au \u094C".splitOn " "))).insert "a" ""

/-- Vowels without a consonant, and all other signs. -/
private def others : Thunk (Std.HashMap String String) := Thunk.mk fun _ => .ofList (pairs
  ("a अ ā आ i इ ī ई u उ ū ऊ ṛ ऋ ṝ ॠ ḷ ऌ ḹ ॡ e ए ai ऐ o ओ au औ ṃ \u0902 ḥ \u0903 ' ऽ 0 ० 1 १ 2 २ 3 ३ 4 ४ 5 ५ 6 ६ 7 ७ 8 ८ 9 ९".splitOn " "))

/-- What the first two letters of a text or the first one stand for, and the rest. -/
private def take? (table : Std.HashMap String String) (text : List Char) : Option (String × List Char) :=
  [2, 1].findSome? fun count => (table[String.ofList (text.take count)]?).map (·, text.drop count)

/-- Writes Sanskrit in Devanagari. A consonant without a vowel gets a sign that says so. -/
private partial def toDevanagari (text : List Char) : String :=
  match text with
  | [] => ""
  | c :: rest =>
    let small := (Unicode.lower c).toList ++ rest
    match take? consonants.get small, take? others.get small with
    | some (consonant, rest), _ =>
      let (vowel, rest) := (take? vowelSigns.get rest).getD ("\u094D", rest)
      consonant ++ vowel ++ toDevanagari rest
    | none, some (other, rest) => other ++ toDevanagari rest
    | none, none => c.toString ++ toDevanagari rest

/-- Writes a text in other letters. -/
def apply (way : Transliteration) (text : String) : String :=
  match way with
  | .alaLc => toAlaLc text.toList
  | .bgnPcgn => toBgnPcgn none text.toList
  | .devanagari => toDevanagari text.toList

end Transliteration

end Biber

import Spell.English
import Spell.Suggest
import Tests.PdfSupport

/-! Which words the dictionaries of `Spell` have. The answers are those of Hunspell, apart from what is noted. -/

open Spell Tests

/-- A small dictionary, words that are right in it, and words that are wrong. -/
structure Case where
  name : String
  affixes : List String
  words : List String
  right : String
  wrong : String

def bytes (lines : List String) : ByteArray :=
  ("\n".intercalate lines ++ "\n").toUTF8

def Case.dictionary (case : Case) : Except String Dictionary :=
  Dictionary.read (bytes ("SET UTF-8" :: case.affixes)) (bytes (toString case.words.length :: case.words))

def compoundAffixes : List String := ["COMPOUNDFLAG C", "COMPOUNDMIN 2", "TRY esianrtolcdugmphbyfvkwöü"]

def cases : List Case := [
  { name := "affixes"
    affixes := ["SFX D Y 2", "SFX D y ied [^aeiou]y", "SFX D 0 ed [aeiou]y", "PFX R Y 1", "PFX R 0 re .", "SFX N N 1", "SFX N 0 er ."]
    words := ["carry/D", "play/DRN"]
    right := "carry carried play played replay replayed player"
    wrong := "carryed plaied recarry recarried ied re replayer" },
  { name := "a suffix after another one"
    affixes := ["SFX A Y 1", "SFX A 0 able/S .", "SFX S Y 1", "SFX S 0 s ."]
    words := ["drink/A"]
    right := "drink drinkable drinkables"
    wrong := "drinks drinkabless drinkablesable" },
  { name := "affixes that only go together, and stems that are no words"
    affixes := ["CIRCUMFIX X", "NEEDAFFIX Z", "PFX A Y 1", "PFX A 0 ge/X .", "SFX A Y 1", "SFX A en t/X .", "SFX E Y 1", "SFX E 0 e ."]
    words := ["machen/A", "Schul/ZE"]
    right := "machen gemacht Schule"
    wrong := "macht Schul" },
  { name := "flags of two characters"
    affixes := ["FLAG long", "NEEDAFFIX Zz", "SFX Aa Y 1", "SFX Aa 0 s ."]
    words := ["word/Aa", "stem/ZzAa"]
    right := "word words stems"
    wrong := "stem" },
  { name := "flags with numbers and names for sets of flags"
    affixes := ["FLAG num", "AF 2", "AF 101,7", "AF 7", "NEEDAFFIX 7", "SFX 101 Y 1", "SFX 101 0 s ."]
    words := ["stem/1", "part/2"]
    right := "stems"
    wrong := "stem part parts" },
  { name := "capitals"
    affixes := ["KEEPCASE K"]
    words := ["word", "Paris", "NASA", "iPhone", "kg/K"]
    right := "word Word WORD Paris PARIS NASA iPhone IPHONE kg"
    wrong := "wORD WoRd paris nasa Nasa iphone Iphone Kg KG" },
  { name := "Turkish capitals"
    affixes := ["LANG tr_TR"]
    words := ["ışık", "iyi"]
    right := "ışık Işık IŞIK iyi İyi İYİ"
    wrong := "IYI Iyi" },
  { name := "the letter ß"
    affixes := ["CHECKSHARPS"]
    words := ["straße"]
    right := "straße Straße STRASSE"
    wrong := "strasse Strasse" },
  { name := "compounds"
    affixes := compoundAffixes ++ ["FORBIDDENWORD F"]
    words := ["haus/C", "tür/C", "schlüssel/C", "hinter", "türhaus/F"]
    right := "haustür Haustür HAUSTÜR haustürschlüssel schlüsselhaus"
    wrong := "hinterhaus haushinter türhaus" },
  { name := "places in a compound"
    affixes := ["COMPOUNDBEGIN B", "COMPOUNDMIDDLE M", "COMPOUNDEND E", "ONLYINCOMPOUND O"]
    words := ["arbeit/B", "arbeits/BMO", "platz/E", "tag/ME"]
    right := "arbeit arbeitsplatz arbeitsarbeitsplatz arbeitstag arbeitstagplatz"
    wrong := "arbeits platzarbeit tagplatz arbeitplatzplatz" },
  { name := "three equal letters"
    affixes := compoundAffixes ++ ["CHECKCOMPOUNDTRIPLE", "SIMPLIFIEDTRIPLE"]
    words := ["schiff/C", "fahrt/C", "platte/C"]
    right := "schiffahrt schiffplatte"
    wrong := "schifffahrt" },
  { name := "compounds that are mistakes"
    affixes := compoundAffixes
    words := ["art/C", "os/C", "kopi/C", "artroskopi", "dokument/C"]
    right := "artroskopi artkopi oskopi dokumentkopiart"
    wrong := "artoskopi" },
  { name := "what Hunspell does not let pass"
    affixes := compoundAffixes
    words := ["nobel/C", "preis/C", "träger/C", "nobelpreis", "Nachrichten", "Börse"]
    right := "nobelpreisträger NACHRICHTEN-BÖRSE"
    wrong := "nobelpreiss NACHRICHTEN-BÖRS" },
  { name := "compounds by rules"
    affixes := ["COMPOUNDMIN 1", "ONLYINCOMPOUND O", "COMPOUNDRULE 3", "COMPOUNDRULE UP", "COMPOUNDRULE UDD*S", "COMPOUNDRULE ZD*S"]
    words := ["0/D", "1/UD", "2/ZD", "7/ZD", "er/PO", "e/SO"]
    right := "1er 2e 7e 10e 11e 21e 70e 101e 2017e"
    wrong := "1e 2er 11er 02e er e" },
  { name := "Hungarian compounds of three words, which can have six syllables without the ending"
    affixes := ["LANG hu_HU", "COMPOUNDFLAG Y", "COMPOUNDMIN 1", "COMPOUNDWORDMAX 2", "COMPOUNDSYLLABLE 6 aáeéiíoóöőuúüű",
      "SFX B Y 2", "SFX B 0 ban [aáoóuú]r", "SFX B 0 ben [eéöőüű]r"]
    words := ["élelmi/Y", "szer/YB", "ipar/YB", "gép/Y"]
    right := "élelmiszer élelmiszerben élelmiszeripar élelmiszeriparban gépipar"
    wrong := "élelmiszeriparipar" },
  { name := "words with hyphens"
    affixes := []
    words := ["well", "known", "e-mail"]
    right := "well-known well-known-well e-mail E-mail -well well-"
    wrong := "well-knwon e known-mail" },
  { name := "other characters for the same"
    affixes := ["ICONV 2", "ICONV ’ '", "ICONV ﬁ fi", "IGNORE \u00AD"]
    words := ["don't", "find"]
    right := "don't don’t ﬁnd fi\u00ADnd"
    wrong := "dont’" },
  { name := "other characters for the same at the end of a word or of its parts"
    affixes := ["ICONV 1", "ICONV ं_ े"]
    words := ["केले"]
    right := "केले केलं केलं-केलं केले-केलं केलं-केले"
    wrong := "केंले केलंकेलं" },
  { name := "numbers and abbreviations"
    affixes := []
    words := ["etc.", "word"]
    right := "etc. word. word... 12 3,5 1.000.000 1-2"
    wrong := "etc 12a 1,,2" } ]

/-- Dictionaries that have their own characters for bytes, as an older one for Polish. -/
def checkEncodings : TestM Unit := do
  let affixes : ByteArray := "SET ISO8859-2\nSFX Y Y 1\nSFX Y 0 ".toUTF8 ++ ⟨#[0xB1]⟩ ++ " .\n".toUTF8
  let words : ByteArray := "1\n".toUTF8 ++ ⟨#[0xBF]⟩ ++ "on/Y\n".toUTF8
  match Dictionary.read affixes words with
  | .error problem => check "an encoding with one byte for each character" false problem
  | .ok dictionary => check "an encoding with one byte for each character" (["żon", "żoną", "Żoną"].all dictionary.isRight)
  let unknown := Dictionary.read "SET KOI8-R\n".toUTF8 "0\n".toUTF8
  check "an encoding that we do not know is no reason to call all words wrong" (unknown matches .error _)

/-- Checks words that a dictionary only has with what comes after them in a text. -/
def checkInText : TestM Unit := do
  match Dictionary.read "BREAK 0\n".toUTF8 (bytes ["4", "bzw.", "Forschungs-", "und", "vor"]) with
  | .error problem => check "words in a text" false problem
  | .ok dictionary =>
    let right := ["bzw", "Forschungs-", "und", "und-", "vor-", "Forschungs", "undd-"].filter (isRightInText [dictionary])
    check "words in a text" (right == ["bzw", "Forschungs-", "und", "und-", "vor-"]) s!"{right}"

/-- Checks what is right and what is suggested in a language with two dictionaries. -/
def checkTogether : TestM Unit := do
  match ["color", "colour"].mapM fun word => Dictionary.read "TRY ou\n".toUTF8 (bytes ["2", "paper", word]) with
  | .error problem => check "two dictionaries" false problem
  | .ok dictionaries =>
    let right := ["paper", "color", "colour", "colur"].filter (isRightInText dictionaries)
    check "what one of two dictionaries has is right" (right == ["paper", "color", "colour"]) s!"{right}"
    let suggestions := ["colur", "papre"].map (suggest dictionaries)
    check "both suggest words, each once" (suggestions == [["color", "colour"], ["paper"]]) s!"{suggestions}"
  check "without a dictionary, nothing is wrong" (isRightInText [] "wrnog" && suggest [] "wrnog" == [])

/-- Checks what a dictionary gets for scientists if it is an English one. -/
def checkScience : TestM Unit := do
  let words := ["additive", "ceded", "like", "nominal", "these"]
  for (language, right, wrong) in [
      ("en_US", "invariance Invariance INVARIANCE Lipschitz Lipschitz's et discretize nonadditive Nonadditive NONADDITIVE nonadditive-like \
          un-additive", "lipschitz invarience discretise nonadditve superceded polynominal overthese unadditive"),
      ("en_GB", "invariance discretise unmodelled stepsize nonadditive Fabrizio Comptonisation", "discretize"),
      ("de_DE", "additive", "invariance nonadditive")] do
    match Dictionary.forScientists language "SET UTF-8\nSFX M Y 1\nSFX M 0 's .\n".toUTF8 (bytes (toString words.length :: words)) with
    | .error problem => check s!"{language} for scientists" false problem
    | .ok dictionary =>
      let mistakes := (right.splitOn " ").filter (!dictionary.isRight ·) ++ (wrong.splitOn " ").filter dictionary.isRight
      check s!"{language} for scientists" mistakes.isEmpty s!"{mistakes}"
      if language == "en_US" then
        let suggestions := ["nonadditve", "Invarience"].map (suggest [dictionary])
        check "suggestions for scientists" (suggestions.map (·.head?) == [some "nonadditive", some "Invariance"]) s!"{suggestions}"

/-- Checks what comes first among the suggestions for some words. -/
def checkSuggestions : TestM Unit := do
  let affixes := ["SET UTF-8", "TRY esianrtolcdugmphbyfvkwzü", "REP 2", "REP f ph", "REP ^alot$ a_lot", "COMPOUNDFLAG C", "COMPOUNDMIN 2",
    "SFX S Y 2", "SFX S y ies [^aeiou]y", "SFX S 0 s [^y]", "PFX D Y 1", "PFX D 0 dis ."]
  let words := ["a", "lot/S", "word/S", "would", "grateful", "great", "wise", "wide", "obedience/D", "dictionary/S", "photograph/S",
    "Deity", "deity", "house/C", "keeper/C", "tür/C", "Paris"]
  let .ok dictionary := Dictionary.read ("\n".intercalate affixes ++ "\n").toUTF8 ("\n".intercalate ("0" :: words) ++ "\n").toUTF8
    | check "a dictionary to suggest from" false
  for (wrong, right) in [("wrod", "word"), ("Wrod", "Word"), ("WROD", "WORD"), ("wordss", "words"), ("wisse", "wise"),
      ("owudl", "would"), ("greatful", "grateful"), ("dissobediance", "disobedience"),
      ("dictionarries", "dictionaries"), ("fotographs", "photographs"), ("alot", "a lot"), ("wordgreat", "word great"), ("diety", "deity"), ("pariss", "Paris"),
      ("housekeper", "housekeeper"), ("keepertur", "keepertür"), ("turhousekeeper", "türhousekeeper"),
      ("great-wrod", "great-word"), ("Paris-Hosue", "Paris-House"), ("wisse-wrod", "wise-word")] do
    let suggestions := suggest [dictionary] wrong
    check s!"{right} comes first for {wrong}" (suggestions.head? == some right) s!"{suggestions}"
  let endless := "".pushn 'e' 100000
  check "nothing is like a word without an end" (!dictionary.isRight endless && suggest [dictionary] endless == [])

def main : IO UInt32 := runTests do
  for case in cases do
    match case.dictionary with
    | .error problem => check case.name false problem
    | .ok dictionary =>
      let wrong := (case.right.splitOn " ").filter (!dictionary.isRight ·)
      check s!"{case.name}: right words" wrong.isEmpty s!"{wrong}"
      let right := (case.wrong.splitOn " ").filter dictionary.isRight
      check s!"{case.name}: wrong words" right.isEmpty s!"{right}"
  checkEncodings
  checkInText
  checkTogether
  checkScience
  checkSuggestions

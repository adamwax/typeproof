import Spell.Check

/-!
# English for scientists

The English dictionaries were made for letters and newspapers. Without the words here, a paper would have dozens that are right
but underlined, such as `invariance`.
-/

namespace Spell

namespace English

/-- Words that the American dictionary lacks, and that stand in at least five of 7,793 papers on arXiv, or of the 40,000 abstracts that
came there in December 2026. Someone has looked through them, so that no common mistakes are among them. -/
private def words : List String := ((include_str "English.txt").splitToList Char.isWhitespace).filter (!·.isEmpty)

/-- What else the British dictionary lacks. -/
private def britishWords : List String := [
  "apocentre", "fibrewise", "haematoxylin", "haemodynamic", "haemodynamics", "parameterisation", "parameterise", "parameterised",
  "parameterises", "parameterising", "pericentre", "synthesisability", "synthesisable", "unmodelled"]

/-- A word with `-ise` in place of `-ize`, as the British, Australian and South African dictionaries have it. It is of no use for
names. -/
private def withS (word : String) : String :=
  if word.contains "siz" then word else ["iza", "ize", "izi"].foldl (init := word) fun word part => word.replace part (part.replace "z" "s")

/-- Lines for the word list of a dictionary such as `en_GB`. In each English one, the flag `M` is for `'s`. -/
private def lines (name : String) : ByteArray :=
  let words := if !["en_GB", "en_AU", "en_ZA"].contains name then words
    else words.map withS ++ words.filter (·.front.isUpper) ++ britishWords
  ("/M\n".intercalate words ++ "/M\n").toUTF8

/-- What scientists put before a word to make another one. Others, such as `pre` and `un`, also stand before many mistakes. A word
of its own, such as `over`, can be there because someone has forgotten the blank after it. -/
private def beginnings : List String := [
  "anti", "auto", "bio", "counter", "eigen", "electro", "geo", "hydro", "hyper", "intra", "macro", "magneto", "micro", "mis-", "multi",
  "nano", "neuro", "non", "photo", "poly", "post", "pseudo", "quasi", "radio", "semi", "sub", "super", "thermo", "ultra", "un-"]

/-- Common misspellings of `polynomial` and `superseded`. -/
private def mistakes : List String := ["polynominal", "superced"]

end English

/-- Reads the two files of the dictionary for a language such as `en_GB`, and adds what it lacks for scientists. -/
def Dictionary.forScientists (language : String) (affixes words : ByteArray) : Except String Dictionary := do
  if !language.startsWith "en_" then read affixes words
  else return { ← read affixes words (English.lines language) with beginnings := English.beginnings, mistakes := English.mistakes }

end Spell

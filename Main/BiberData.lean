import Biber.Unicode
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
`lake exe biber-data` writes the files in `Biber/Unicode`. They hold what `leanbiber` needs of Unicode's data and are in
Git, so it only has to run again for another version of Unicode. The versions here are those that Biber 2.24 has.

All numbers in the files are hexadecimal. `41-5A` is a range of characters.
-/

open System (FilePath)

def characterData : String := "https://www.unicode.org/Public/15.0.0/ucd/"
/-- Which characters belong to the one before them. -/
def clusterData : String := "https://www.unicode.org/Public/8.0.0/ucd/auxiliary/GraphemeBreakProperty.txt"
def collationTable : String := "https://www.unicode.org/Public/UCA/13.0.0/allkeys.txt"
def mappings : String := "https://www.unicode.org/Public/MAPPINGS/"
def localeData : String := "https://raw.githubusercontent.com/unicode-org/cldr/"

def download (address : String) : IO String :=
  IO.Process.run { cmd := "curl", args := #["--fail", "--silent", "--show-error", "--proto", "=https", address] }

/-- The lines of a file without comments and empty ones. -/
def linesOf (address : String) : IO (Array String) := do
  let lines := ((← download address).splitOn "\n").toArray.map fun line => ((line.splitOn "#").headD "").trimAscii.copy
  return lines.filter (!·.isEmpty)

/-! ## Numbers and ranges -/

def hex (n : Nat) : String :=
  (String.ofList (Nat.toDigits 16 n)).map Char.toUpper

def unhex! (text : String) : Nat :=
  text.foldl (init := 0) fun n c => 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 55

/-- The numbers in a text, with white space between them. -/
def numbers (text : String) : Array Nat :=
  ((text.splitOn " ").filter (!·.isEmpty)).toArray.map unhex!

/-- The fields of a line. -/
def fields (line : String) : Array String :=
  ((line.splitOn ";").map (·.trimAscii.copy)).toArray

/-- The ends of a range such as `0041..005A`. -/
def ends (range : String) : Nat × Nat :=
  match range.splitOn ".." with
  | [first, last] => (unhex! first, unhex! last)
  | _ => (unhex! range, unhex! range)

def rangeText (first last : Nat) (mark : String := "-") : String :=
  if first == last then hex first else hex first ++ mark ++ hex last

/-! ## Properties -/

/-- The ranges of characters with each value of a property, by its name. -/
abbrev Property := Std.TreeMap String (Array (Nat × Nat))

def Property.add (property : Property) (name : String) (first last : Nat) : Property :=
  property.alter name fun ranges? => some <|
    let ranges := ranges?.getD #[]
    match ranges.back? with
    | some (start, stop) => if stop + 1 == first then ranges.pop.push (start, last) else ranges.push (first, last)
    | none => #[(first, last)]

def Property.lines (property : Property) : List String :=
  property.toList.map fun (name, ranges) => " ".intercalate (name :: ranges.toList.map fun (first, last) => rangeText first last)

/-- A line of `UnicodeData.txt`, or two for a range. -/
structure Character where
  first : Nat
  last : Nat
  fields : Array String

def characters (lines : Array String) : Array Character :=
  lines.foldl (init := #[]) fun characters line =>
    let fields := fields line
    let code := unhex! fields[0]!
    if fields[1]!.endsWith "Last>" then characters.modify (characters.size - 1) ({ · with last := code })
    else characters.push { first := code, last := code, fields }

def categories (characters : Array Character) : Property :=
  characters.foldl (init := {}) fun property c => property.add c.fields[2]! c.first c.last

def combiningClasses (characters : Array Character) : Property :=
  characters.foldl (init := {}) fun property c =>
    let number := c.fields[3]!.toNat!
    if number == 0 then property else property.add (hex number) c.first c.last

/-- Reads a file with a name for each range, and leaves out names that nobody asks for. -/
def namedRanges (lines : Array String) (isNeeded : String → Bool := fun _ => true) : Property :=
  let ranges := (lines.map fun line => let fields := fields line; (ends fields[0]!, fields[1]!)).filter (isNeeded ·.2)
  (ranges.qsort (·.1.1 < ·.1.1)).foldl (init := {}) fun property ((first, last), name) => property.add name first last

/-! ## Decompositions -/

/-- Each character with what it is equivalent to. A `=` says that the two characters are not put together again. -/
def decompositions (characters : Array Character) (exclusions : Array String) : List String :=
  let excluded := exclusions.map unhex!
  let classOf := characters.foldl (init := ({} : Std.TreeMap Nat String)) fun classes c => classes.insert c.first c.fields[3]!
  let isStarter (code : Nat) := classOf.getD code "0" == "0"
  characters.toList.filterMap fun c =>
    let text := c.fields[5]!
    if text.isEmpty || text.startsWith "<" then none
    else
      let parts := numbers text
      let isLasting := parts.size == 1 || excluded.contains c.first || !isStarter c.first || !isStarter parts[0]!
      some s!"{hex c.first}{if isLasting then "=" else " "}{" ".intercalate (parts.toList.map hex)}"

/-! ## Upper and lower case -/

/-- Puts characters together that are next to each other or every other one, and change by the same number. -/
def caseRuns (mark : String) (pairs : Array (Nat × Nat)) : List String := Id.run do
  let mut lines := #[]
  let mut k := 0
  while k < pairs.size do
    let (first, target) := pairs[k]!
    let step := if pairs[k + 1]? == some (first + 1, target + 1) then 1 else 2
    let mut count := 1
    while pairs[k + count]? == some (first + count * step, target + count * step) do count := count + 1
    lines := lines.push s!"{mark} {rangeText first (first + (count - 1) * step) (if step == 1 then "-" else "/")} {hex target}"
    k := k + count
  return lines.toList

/-- What `l`ower, `t`itle, and `u`pper case make of characters. Title case is only there where it is not upper case. A `/`
stands between the ends of a range of which only every other character counts. -/
def cases (characters : Array Character) (special : Array String) : List String :=
  let special := (special.map fields).filter fun fields => fields.size == 5
  let isSpecial (code column : Nat) := special.any fun fields =>
    unhex! fields[0]! == code && (numbers fields[column]!).size > 1
  let column (mark : String) (simple full : Nat) : List String :=
    let pairs := characters.filterMap fun c =>
      let target := c.fields[simple]!
      let isUpper := mark == "t" && target == c.fields[12]!
      if target.isEmpty || isUpper || isSpecial c.first full then none else some (c.first, unhex! target)
    caseRuns mark pairs ++ special.toList.filterMap fun fields =>
      if (numbers fields[full]!).size > 1 then
        some s!"{mark} {" ".intercalate ((unhex! fields[0]! :: (numbers fields[full]!).toList).map hex)}"
      else none
  column "l" 13 1 ++ column "t" 14 2 ++ column "u" 12 3

/-! ## Collation -/

structure Weights where
  primary : Nat
  secondary : Nat
  tertiary : Nat
deriving BEq, Inhabited

/-- `1FA2.25:8`, or only `1FA2` for the weights that most characters have on the lower levels. -/
def Weights.text (weights : Weights) : String :=
  (if weights.primary == 0 then "" else hex weights.primary)
    ++ (if weights.secondary == 0x20 then "" else s!".{hex weights.secondary}")
    ++ (if weights.tertiary == 2 then "" else s!":{hex weights.tertiary}")

/-- An entry of the table, such as `006C 00B7 ; [.20D6.0020.0002][.0000.0118.0002]`. -/
def collationEntry? (line : String) : Option (Array Nat × Array Weights) := do
  let fields := fields line
  guard (fields.size == 2 && !line.startsWith "@")
  let weights := ((fields[1]!.splitOn "[").drop 1).toArray.map fun element =>
    let weights := (((element.drop 1).dropEnd 1).copy.splitOn ".").toArray.map unhex!
    { primary := weights[0]!, secondary := weights[1]!, tertiary := weights[2]! }
  return (numbers fields[0]!, weights)

/-- The table without the characters that normalization takes apart. In a range with `-`, each primary weight is one more
than the last, and in one with `=`, all characters have the same weights. Contracted characters have `+` between them. -/
def collation (lines : Array String) (characters : Array Character) : List String := Id.run do
  let decomposed := characters.foldl (init := ({} : Std.TreeSet Nat)) fun set c =>
    if c.fields[5]!.isEmpty || c.fields[5]!.startsWith "<" then set else set.insert c.first
  let entries := (lines.filterMap collationEntry?).filter fun (codes, _) =>
    !(codes.size == 1 && decomposed.contains codes[0]!)
  let entries := entries.qsort fun (a, _) (b, _) => a.toList < b.toList
  let mut result := #[]
  let mut k := 0
  while k < entries.size do
    let (codes, elements) := entries[k]!
    let next (count step : Nat) : Bool :=
      codes.size == 1 && elements.size == 1 && entries[k + count]? == some (#[codes[0]! + count],
        #[{ elements[0]! with primary := elements[0]!.primary + count * step }])
    let step := if next 1 1 then 1 else 0
    let mut count := 1
    while next count step do count := count + 1
    let text := " ".intercalate (elements.toList.map Weights.text)
    let range := rangeText codes[0]! (codes[0]! + count - 1) (if step == 1 then "-" else "=")
    result := result.push s!"{if codes.size == 1 then range else "+".intercalate (codes.toList.map hex)} {text}"
    k := k + count
  return result.toList

/-! ## Orders of languages -/

/-- Where CLDR still has its older rules with tags, such as `<reset>c</reset><p>č</p><t>Č</t>` for `&c<č<<<Č`. -/
def markedFolder : String := "release-22-1/common"

/-- The order of a locale in Biber: the rules of CLDR that it follows, and what it does differently. -/
structure Order where
  locale : String
  /-- The locale that has the rules, where its file is, and which of its orders they are. -/
  origin : String := locale
  folder : String := "release-30/common"
  type : String := "standard"
  alternative : String := ""
  /-- Parts of the rules, and what stands there instead. -/
  changes : List (String × String) := []
  /-- Texts whose weights do not follow from the rules. -/
  exceptions : List (String × String) := []

def orders : List Order :=
  let without (parts : List String) : List (String × String) := parts.map (·, "")
  let croatian := [("dž", "1FEC"), ("ǆ", "1FEC:3"), ("Dž", "1FEC:7 .0:7"), ("ǅ", "1FEC:7 .0:D"), ("DŽ", "1FEC:8"), ("Ǆ", "1FEC:9"),
    ("lj", "20D7"), ("ǉ", "20D7:3"), ("Lj", "20D7:7 .0:7"), ("ǈ", "20D7:7 .0:D"), ("LJ", "20D7:8"), ("Ǉ", "20D7:9"),
    ("nj", "2119"), ("ǌ", "2119:3"), ("Nj", "2119:7 .0:7"), ("ǋ", "2119:7 .0:D"), ("NJ", "2119:8"), ("Ǌ", "2119:9")]
  /- In Japanese, the narrow letters of Korean stay as they are. -/
  let halfKorean := (List.range' 0xFFA0 0x3F).map fun code => s!"<i>{Char.ofNat code}</i>"
  let finnish := ["D", "G", "N", "T", "Z"].map fun letter => (letter ++ "\u0335", letter)
  let unchanged : List Order := ["af", "be", "bn", "cs", "cy", "dsb", "eo", "es", "et", "fil", "fr_CA", "gu", "haw", "hi", "hy",
    "ig", "is", "kl", "kn", "kok", "lkt", "ln", "lt", "mr", "mt", "nb", "om", "or", "pl", "ro", "sk", "sr", "sv", "te", "tr", "vo", "wae", "yo"].map fun locale => { locale }
  let proposed : List Order := ["hu", "sl", "sq"].map fun locale => { locale, alternative := "proposed" }
  let seeds : List Order := ["nso", "tn"].map fun locale => { locale, folder := "release-30/seed" }
  unchanged ++ proposed ++ seeds ++ [
    { locale := "ar", type := "compat", exceptions := [("ﲐ", "2737.21:1B"), ("ﱝ", "2737.21:1D")] },
    { locale := "as", changes := [("[before 1]ত<ৎ=ত্\u200D", "[2A5B FFEF]<ৎ=ত্\u200D<ত")] },
    { locale := "az", changes := without ["&E<ə<<<Ə"] },
    { locale := "bs", origin := "hr", exceptions := croatian },
    { locale := "bs_Cyrl", origin := "sr" },
    { locale := "ca", alternative := "proposed", exceptions := [("ll", "20D7"), ("l·l", "20D7:3"), ("lL", "20D7:7 .0 .0:7"),
      ("l·L", "20D7:7 .0 .0:D"), ("Ll", "20D7:7 .0:8 .0:7"), ("L·l", "20D7:7 .0:8 .0:D"), ("LL", "20D7:8"), ("L·L", "20D7:9")] },
    { locale := "cu", exceptions := [("ԋ", "2448"), ("Ԋ", "2448:8")]
      changes := (["о", "ѡ", "ꙍ", "є", "ꙋ", "у", "ѧ"].map fun letter => (s!"<<< {letter}", s!"<<<<{letter}")) ++ [("& Н", "&[2448]"),
        ("& Т", "&[247E]"), ("я <<< Я <", "&я <"), ("< ѯ <<< Ѯ < ѱ <<< Ѱ < ѳ <<< Ѳ < ѵ <<< Ѵ", "")] },
    { locale := "da", alternative := "proposed", changes := [("[before 1]ʒ", "[before 1]ǀ"), ("<<<Ä", "<<<Ä<<ę<<<Ę")],
      exceptions := [("aa", "22FD:3"), ("aA", "22FD:7 .0:8"), ("Aa", "22FD:7 .0"), ("AA", "22FD:9")] },
    { locale := "de__phonebook", origin := "de", type := "phonebook", exceptions := [("ä", "1FA2.21 2007"),
      ("Ä", "1FA2.21:8 2007:8"), ("ö", "213C.21 2007"), ("Ö", "213C.21:8 2007:8"), ("ü", "2217.21 2007"), ("Ü", "2217.21:8 2007:8")] },
    { locale := "de_AT_phonebook", origin := "de_AT", type := "phonebook" },
    { locale := "ee", changes := without ["<ɖ<<<Ɖ", "&E<ɛ<<<Ɛ", "&F<ƒ<<<Ƒ", "<ɣ<<<Ɣ", "<ŋ<<<Ŋ", "&O<ɔ<<<Ɔ", "&V<ʋ<<<Ʋ"] },
    { locale := "es__traditional", origin := "es", type := "traditional" },
    { locale := "fa", changes := [("[before 1]ا", "[2671 FFF0]"), ("<ء", "&[2673 FFEF]<ء"), ("<<<ئ", "<<<ئ<ٮ")] },
    { locale := "fi", changes := ("&Y<<ü", "&V<<w<<<W&Y<<ü") :: finnish },
    { locale := "fi__phonebook", origin := "fi", changes := finnish },
    { locale := "fo", alternative := "proposed",
      exceptions := [("aa", "22FD:D .0 .0"), ("aA", "22FD:D .0 .0:8"), ("Aa", "22FD:D .0:8 .0"), ("AA", "22FD:D .0:8 .0:8")] },
    { locale := "fy", folder := "release-42/common" },
    { locale := "ha", changes := without ["&B<ɓ<<<Ɓ", "&D<ɗ<<<Ɗ", "&K<ƙ<<<Ƙ", "&Y<ƴ<<<ʼy<<<'y<<<Ƴ<<<ʼY<<<'Y"],
      exceptions := [("ʼy", "227C:3"), ("'y", "227C:4"), ("ʼY", "227C:9"), ("'Y", "227C:A")] },
    { locale := "he", changes := [("'\\\"'", "\"")] },
    { locale := "hr", exceptions := croatian },
    { locale := "ja", folder := markedFolder, changes := without halfKorean
      exceptions := [("ﾞ", ".37"), ("ﾟ", ".38"), ("ｰ", "1F60"), ("･", "221"), ("｟", "33E"), ("｠", "33F")] },
    { locale := "kk", exceptions := [("ꙶ", "24FC:4 .2B:4")] },
    { locale := "lv", changes := without ["&I<<y<<<Y"] },
    { locale := "mk", changes := [("&ԃ", "&[23BA]")] },
    { locale := "ml", changes := [("&ൌ<<ൗ", "&[2C4C]<ൗ<<<ൌ")] },
    { locale := "nn", origin := "nb" },
    { locale := "pa", changes := [("&ੜ<੍", "&[2AAD]<੍<ਾ<ਿ<ੀ<ੁ<ੂ<ੇ<ੈ<ੋ<ੌ")] },
    { locale := "sa", folder := "release-30/seed", alternative := "proposed" },
    { locale := "se", changes := [("[before 1]h", "[205C]"), ("[before 1]o", "[2136]"), ("[before 1]u", "[21FB]"),
      ("[before 1]ǀ", "[22F6]"), ("<å", "&[22FA]<å")] },
    { locale := "si", changes := [("&ඥ<ඤ", "&[2C6B]<ඥ<ඤ")] },
    { locale := "si__dictionary", origin := "si", type := "dictionary" },
    { locale := "sr_Latn", origin := "hr", exceptions := croatian },
    { locale := "sv__reformed", origin := "sv", type := "reformed" },
    { locale := "ta", changes := [("&ஔ<ஂ", "&[2B4D FFEF]<ஂ"), ("&ஹ<க்ஷ", ""), ("&[before 1]ஹ<ஹ்", "&[2B64 FFEF]<ஹ்<ஹ<க்ஷ்<க்ஷ"),
      ("&[before 1]க்ஷ<க்ஷ்", "")] },
    { locale := "th", changes := [("[before 1]๚", "[040A]"), ("&๛", "&[040D]"), ("[before 1]ะ", "[3244]"), ("&ๅํ<<<ํๅ", ""),
      ("&ไ", "&[3255]")],
      exceptions := [("ๅํ", "3245 3248:4"), ("์", ".D3 .FFF0")] },
    { locale := "to", exceptions := [("ŋ", "2119:D .0"), ("Ŋ", "2119:D .0:8")] },
    { locale := "ug_Cyrl", origin := "sr", changes := [("[reorder Cyrl]", "&Е<ә<<<Ә"), ("[suppressContractions [Ии]]", "")] },
    { locale := "uk", changes := [("&ꙇ", "&[23ED]<ꙇ<<<Ꙇ")] },
    { locale := "ur", changes := [("<آ", "&[2673 FFBF]<آ"), ("<<ۓ", "<<ۓ<ٮ")] },
    { locale := "vi", exceptions := [("\u0309", ".25 .21"), ("\u0303", ".25 .22"), ("\u0301", ".25 .23"), ("\u0323", ".25 .24")] },
    { locale := "wo", folder := "release-30/seed", changes := without ["<ŋ<<<Ŋ"] },
    { locale := "zh", type := "private-pinyin" },
    { locale := "zh__zhuyin", origin := "zh", type := "private-pinyin", exceptions := [("ˉ", ".119"), ("ˊ", "19A"), ("ˇ", "19B"),
      ("ˋ", "19C"), ("˙", "19D"), ("˪", "19E"), ("˫", "19F")] }]

/-- The orders that have lists of ideographs, by the names of the files for these. -/
def ideographs : List (String × Order) :=
  let chinese (type : String) (alternative : String := "") : Order := { locale := "zh", folder := markedFolder, type, alternative }
  [("pinyin", chinese "pinyin" "short"), ("stroke", chinese "stroke" "short"), ("zhuyin", chinese "zhuyin" "short"),
    ("gb2312", chinese "gb2312han"), ("big5", chinese "big5han"), ("japanese", { locale := "ja", folder := markedFolder }),
    ("korean", { locale := "ko", folder := markedFolder })]

/-- Puts characters where the rules have escapes such as `\u200D` and `''`. -/
def unescape (text : String) : String :=
  let parts := (text.replace "''" "'").splitOn "\\u"
  (parts.drop 1).foldl (init := parts.headD "") fun text part =>
    text ++ .singleton (.ofNat (unhex! (part.take 4).copy)) ++ (part.drop 4).copy

/-- A letter in a rule, such as the `ć` in `&c<č<<<Č<ć`. -/
structure Step where
  /-- What sets it apart from the one before: 1 for being another letter, 2 for an accent, 3 for its case, and 0 for nothing.
  In Church Slavic, 4 is for another form of the letter, which counts more than the case of that form. -/
  level : Nat
  text : String
  /-- What it has to stand after, such as the `ァ` in `&[before 3]ァ<<<ァ|ー`. -/
  context : String := ""
  /-- What it stands for besides the letter, such as the `h` in `&t<<<þ/h`. -/
  extension : String := ""

structure Rule where
  /-- What the letters come after. It can also be the name of a place, such as `[last regular]`. -/
  anchor : String
  /-- The level at which the letters come before the anchor. It is 0 if they come after it. -/
  before : Nat := 0
  /-- The weights after which the new letters come, if there is no anchor. -/
  start : Array Nat := #[]
  steps : Array Step := #[]

/-- Reads what follows a `&`. -/
def Rule.ofText (text : String) : Rule :=
  let (option, text) := match text.splitOn "]" with
    | [option, text] => (((option.splitOn "[")[1]?.getD "").splitOn " ", text)
    | _ => ([""], text)
  let isNamed := ["first", "last"].contains (option.headD "")
  let parts := text.foldl (init := #[("", "")]) fun parts c =>
    let (mark, known) := parts.back!
    if "<=/*".contains c then
      if known.isEmpty && parts.size > 1 then parts.pop.push (mark.push c, "") else parts.push (.singleton c, "")
    else if c.isWhitespace || c == '\u200E' then parts
    else parts.pop.push (mark, known.push c)
  let steps := (parts.extract 1).foldl (init := (#[] : Array Step)) fun steps (mark, text) =>
    if mark == "/" then steps.modify (steps.size - 1) ({ · with extension := text })
    else
      let step (text : String) : Step := { level := (mark.toList.filter (· == '<')).length, text }
      if mark.endsWith "*" then steps ++ text.toList.map (step ∘ String.singleton) else steps.push (step text)
  { anchor := if isNamed then s!"[{" ".intercalate option}]" else parts[0]!.2, steps
    before := if option[0]? == some "before" then unhex! (option[1]?.getD "") else 0
    start := if isNamed || option.contains "before" || option == [""] then #[] else (option.map unhex!).toArray }

/-- Reads the older rules with tags. -/
def markedRules (xml : String) : List Rule := Id.run do
  let xml := String.join ((xml.splitOn "<!--").map fun part => ((part.splitOn "-->").getLast?).getD "")
  let unquote (text : String) : String :=
    [("&quot;", "\""), ("&lt;", "<"), ("&gt;", ">"), ("&amp;", "&")].foldl (init := text) fun text (name, c) => text.replace name c
  let mut rules : Array Rule := #[]
  let mut context := ""
  for element in (xml.splitOn "<").drop 1 do
    let (tag, text) := match element.splitOn ">" with
      | tag :: text => (tag.splitOn " ", unquote (">".intercalate text))
      | [] => ([], "")
    let name := tag.headD ""
    if name == "reset" then
      let before := (["primary", "secondary", "tertiary"].idxOf? (((tag[1]?.getD "").splitOn "\"")[1]?.getD "")).elim 0 (· + 1)
      rules := rules.push { anchor := text, before }
    else if name.startsWith "last_non_ignorable" then rules := rules.modify (rules.size - 1) ({ · with anchor := "[last regular]" })
    else if name == "context" then context := text
    else if name == "extend" then
      rules := rules.modify (rules.size - 1) fun rule =>
        { rule with steps := rule.steps.modify (rule.steps.size - 1) ({ · with extension := text }) }
    else if let some level := ["i", "p", "s", "t"].idxOf? (name.take 1).copy then
      if name.length > 2 || name.length == 2 && !name.endsWith "c" then continue
      let texts := if name.endsWith "c" then (text.toList.filter (!·.isWhitespace)).map String.singleton else [text]
      rules := rules.modify (rules.size - 1) fun rule =>
        { rule with steps := rule.steps ++ (texts.map fun text => { level, text, context : Step }).toArray }
      context := ""
  return rules.toList

/-- The settings and the rules of an order, with what Biber does differently. -/
def Order.read (order : Order) : IO (String × List Rule) := do
  let { origin, folder, type, alternative, changes, .. } := order
  let address := s!"{localeData}{folder}/collation/{origin}.xml"
  let isWanted (collation : String) : Bool :=
    let tag := ((collation.splitOn ">").headD "").replace "'" "\""
    tag.contains s!"type=\"{type}\"" && if alternative.isEmpty then !tag.contains "alt=" else tag.contains s!"alt=\"{alternative}\""
  let find (file separator : String) : String × String :=
    match (((file.splitOn "<collation ").find? isWanted).getD "").splitOn separator with
    | settings :: rules => (settings, separator.intercalate rules)
    | [] => ("", "")
  let change (rules : String) : String := changes.foldl (init := rules) fun rules (old, new) => rules.replace old new
  if folder == markedFolder then
    let (settings, rules) := find (← download address) "<rules>"
    return (settings, markedRules (change rules))
  let (_, rules) := find ("\n".intercalate (← linesOf address).toList) "<![CDATA["
  match (change (unescape ((rules.splitOn "]]>").headD ""))).splitOn "&" with
  | settings :: rules => return (settings, rules.map .ofText)
  | [] => return ("", [])

/-- The weights of characters, and of those that belong together. -/
abbrev Table := Std.HashMap String (Array Weights)

open Biber.Unicode (nfd lowerCase upperCase combiningClass)

/-- The weights of a text. -/
partial def Table.weights (table : Table) (text : String) : Array Weights :=
  go (nfd text).toList
where
  go (text : List Char) : Array Weights :=
    if text.isEmpty then #[] else
    let lengths := (List.range' 2 (text.length - 1)).reverse
    let length := (lengths.find? fun length => table.contains (.ofList (text.take length))).getD 1
    table.getD (.ofList (text.take length)) #[] ++ go (text.drop length)

/-- The last weights of the letters in a text. -/
def Table.cases (table : Table) (text : String) : Array Nat :=
  let letters := (nfd text).toList.filter (combiningClass · == 0)
  let cases := letters.map fun c => (((table.weights (.singleton c))[0]?).filter (·.tertiary != 0)).elim 2 (·.tertiary)
  if cases.isEmpty then #[2] else cases.toArray

/-- Puts marks in an order of their own that otherwise count for nothing. They come before all other accents, so each has a
weight in addition to that of a letter without accents. This is for Church Slavic, where accents count from the end. -/
def Rule.applyToMarks (rule : Rule) (table : Table) : Table :=
  (rule.steps.foldl (init := (table, 0)) fun (table, place) { level, text, .. } =>
    let place := if level == 2 then place + 1 else place
    let weights := if place == 0 then #[] else
      #[{ primary := 0, secondary := 0xFF00 + place, tertiary := 0 }, { primary := 0, secondary := 0x20, tertiary := 2 }]
    (table.insert (nfd text) weights, place)).1

/-- Gives weights to marks that stand for the letter before them or for its vowel, as in `&[before 3]ァ<<<ァ|ー`. -/
def Rule.applyInContext (rule : Rule) (table : Table) : Table :=
  let { primary, secondary, tertiary } := (table.weights rule.anchor)[0]!
  rule.steps.foldl (init := table) fun table { context, text, extension, .. } =>
    let weights := table.weights context ++ #[{ primary, secondary, tertiary := tertiary - 1 }] ++ table.weights extension
    let table := table.insert (nfd (context ++ text)) weights
    let isHalfWidth := context.front.val >= 0xFF00
    if isHalfWidth && text == "ー" then table.insert (context ++ "ｰ") weights else table

/-- Gives the letters of a rule their weights. New ones get the numbers after the anchor if these are free, and otherwise a
second weight, which is greater than that of any other letter. -/
def Rule.apply (rule : Rule) (default : Table) (isFree : Nat → Bool) (table : Table) : Table := Id.run do
  let { anchor, before, start, steps } := rule
  let mut table := table
  let mut weights := if start.isEmpty then table.weights anchor else #[{ primary := start.back!, secondary := 0x20, tertiary := 2 }]
  let place := weights.size - 1 - ((weights.reverse.findIdx? (·.primary != 0)).getD 0)
  let front := weights.extract 0 place
  let { primary, secondary, tertiary } := weights[place]!
  let afterPlace := weights.size - place - 1
  let countOf (level : Nat) : Nat := (steps.filter (·.level == level)).size
  let count := countOf 1
  /- In Tamil, a consonant without its vowel comes before the same one with it. -/
  let isTamil := before == 1 && steps.any fun step => combiningClass step.text.back == 9
  let start :=
    if !start.isEmpty then start
    else if isTamil then #[primary, 0xFFEF]
    else if before == 1 then #[primary - count - 1]
    else if (List.range count).all fun k => isFree (primary + 1 + k) then #[primary]
    else if isFree (primary + 1) then #[primary + 1, 0xFFF0]
    else #[primary, 0xFFF0]
  let mut letter := if isTamil then #[primary, 0xFFF0 + count] else if start == #[primary, 0xFFF0] then start else #[primary]
  if letter.size > 1 then
    for text in [anchor, lowerCase anchor, upperCase anchor] do
      table := table.insert (nfd text) (front ++ letter.map ({ primary := ·, secondary, tertiary := (default.cases text)[0]! }))
  let mut accent := if before == 2 then secondary - countOf 2 - 1 else secondary
  let mut case := tertiary
  let mut last := anchor
  let mut letters := 0
  let mut form := 0
  for { level, text, extension, .. } in steps do
    let cases := default.cases text
    let isOtherLetter := lowerCase text == text && lowerCase last != text
    if level == 1 then
      letters := letters + 1
      letter := start.modify (start.size - 1) (· + letters)
      accent := 0x20
      form := 0
    if level == 2 then accent := accent + 1
    if level == 4 then form := form + 1
    case := if level == 3 && cases.size == 1 && cases[0]! < 0x10 && (isOtherLetter || !extension.isEmpty) then case + 1 else cases[0]!
    last := text
    if level > 0 then
      let more := if form > 0 then #[case] else if extension.isEmpty then cases.extract 1 else .replicate afterPlace case
      let more := more.map ({ primary := 0, secondary := 0, tertiary := · }) ++ table.weights extension
      let tertiary := if form > 0 then 0xFF00 + form else case
      weights := front ++ letter.map ({ primary := ·, secondary := accent, tertiary }) ++ more
    table := table.insert (nfd text) weights
  return table

/-- The line for an order, such as `cs 63+30C 1FD7;63+68 2076`. It has what differs from the default table. After a `<`, accents
count from the end of a text, and after a `>`, Katakana comes after Hiragana where nothing else differs. -/
def Order.line (order : Order) (default : Table) (isFree : Nat → Bool) : IO String := do
  let (settings, rules) ← order.read
  let codes (text : String) : String := "+".intercalate (text.toList.map (hex ·.toNat))
  let separate := if settings.contains "suppressContractions" then ["Й", "й"].map nfd else []
  let table := separate.foldl (init := default) fun table text =>
    table.insert text (text.toList.toArray.flatMap (default.weights <| .singleton ·))
  let (inContext, rules) := rules.partition (·.steps.any (!·.context.isEmpty))
  let table := rules.foldl (init := table) fun table rule =>
    if rule.anchor == "[first secondary ignorable]" then rule.applyToMarks table
    else if rule.anchor.startsWith "[" && rule.anchor.length > 1 then table
    else rule.apply default isFree table
  let table := inContext.foldl (init := table) fun table rule => rule.applyInContext table
  let changed := table.toList.filterMap fun (text, weights) =>
    let isKnown := default[text]? == some weights || !default.contains text && Table.weights (table.erase text) text == weights
    if isKnown || order.exceptions.any (nfd ·.1 == text) then none
    else some (" ".intercalate (codes text :: weights.toList.map Weights.text))
  let entries := changed ++ order.exceptions.map fun (text, weights) => s!"{codes (nfd text)} {weights}"
  let entries := (entries.toArray.qsort (· < ·)).toList
  let mark := if settings.contains "backwards 2" then "<" else if settings.contains "hiraganaQuaternary" then ">" else ""
  return s!"{lowerCase order.locale} {mark}{";".intercalate entries}"

/-- The lines of a list of ideographs. Where CLDR has a heading, such as a letter in pinyin, a new line starts. In Korean, the
ideographs of a syllable stand after it. -/
def ideographLines (rules : List Rule) : List String :=
  match rules.find? (·.anchor == "[last regular]") with
  | some { steps, .. } =>
    (String.join (steps.toList.map fun { text, .. } => if text.startsWith "\uFDD0" then "\n" else text)).splitOn "\n"
  | none => rules.map fun { anchor, steps, .. } => String.join (anchor :: steps.toList.map (·.text))

/-! ## Encodings -/

/-- The encodings with one byte for each character, by the names that Perl has for them, with their files in `mappings`. -/
def encodings : List (String × String) :=
  let numbered (name folder start : String) (numbers : List Nat) : List (String × String) :=
    numbers.map fun number => (s!"{name}{number}", s!"{folder}/{start}{number}.TXT")
  numbered "iso-8859-" "ISO8859" "8859-" ((List.range' 1 16).filter (· != 12)) ++
    numbered "cp" "VENDORS/MICSFT/WINDOWS" "CP" (874 :: List.range' 1250 9) ++
    numbered "cp" "VENDORS/MICSFT/PC" "CP" [437, 737, 775, 850, 852, 855, 857, 860, 861, 862, 863, 865, 866, 869] ++
    [("koi8-r", "VENDORS/MISC/KOI8-R.TXT"), ("koi8-u", "VENDORS/MISC/KOI8-U.TXT"), ("MacRoman", "VENDORS/APPLE/ROMAN.TXT"),
      ("MacCentralEurRoman", "VENDORS/APPLE/CENTEURO.TXT"), ("MacCyrillic", "VENDORS/APPLE/CYRILLIC.TXT"),
      ("nextstep", "VENDORS/NEXT/NEXTSTEP.TXT")]

/-- What the bytes from 0x80 on stand for in a file with lines such as `0xA1 0x0104`. U+FFFD is no character. -/
def upperHalf (lines : Array String) : Array Nat :=
  lines.foldl (init := .replicate 128 0xFFFD) fun codes line =>
    match ((line.map fun c => if c == '\t' then ' ' else c).splitOn " ").filter (!·.isEmpty) with
    | [byte, code] =>
      let number (text : String) : Nat := unhex! (text.drop 2).copy.toUpper
      if number byte < 0x80 then codes else codes.set! (number byte - 0x80) (number code)
    | _ => codes

/-- An encoding, with a range for characters that follow each other. -/
def encodingLine (name : String) (codes : Array Nat) : String :=
  let ranges := codes.foldl (init := (#[] : Array (Nat × Nat))) fun ranges code =>
    match ranges.back? with
    | some (first, last) => if last + 1 == code then ranges.pop.push (first, code) else ranges.push (code, code)
    | none => #[(code, code)]
  " ".intercalate (name :: ranges.toList.map fun (first, last) => rangeText first last)

def main : IO Unit := do
  let folder : FilePath := "Biber" / "Unicode"
  IO.FS.createDirAll folder
  let write (name : String) (lines : List String) : IO Unit :=
    IO.FS.writeFile (folder / name) (String.join (lines.map (· ++ "\n")))
  let characters := characters (← linesOf (characterData ++ "UnicodeData.txt"))
  let scripts := namedRanges (← linesOf (characterData ++ "Scripts.txt"))
  let others := namedRanges (← linesOf (characterData ++ "PropList.txt")) ["Dash", "Diacritic"].contains
  let clusters := namedRanges (← linesOf clusterData) ["Extend", "SpacingMark"].contains
  write "properties.txt" ((categories characters).lines ++ scripts.lines ++ others.lines ++ clusters.lines)
  write "combining.txt" (combiningClasses characters).lines
  write "decompositions.txt" (decompositions characters (← linesOf (characterData ++ "CompositionExclusions.txt")))
  write "cases.txt" (cases characters (← linesOf (characterData ++ "SpecialCasing.txt")))
  let collationLines ← linesOf collationTable
  write "collation.txt" (collation collationLines characters)
  let entries := collationLines.filterMap collationEntry?
  let table : Table := .ofList (entries.toList.map fun (codes, weights) => (.ofList (codes.toList.map .ofNat), weights))
  let used : Std.HashSet Nat := .ofArray (entries.flatMap fun (_, weights) => weights.map (·.primary))
  write "orders.txt" (← orders.mapM (·.line table (!used.contains ·)))
  IO.FS.createDirAll (folder / "ideographs")
  for (name, order) in ideographs do
    write s!"ideographs/{name}.txt" (ideographLines (← order.read).2)
  let encodings ← encodings.mapM fun (name, path) => return (name, upperHalf (← linesOf (mappings ++ path)))
  /- This one has the euro sign, and is not among Unicode's. -/
  let withEuro := encodings.filterMap fun (name, codes) =>
    if name == "cp850" then some ("cp858", codes.set! 0x55 0x20AC) else none
  write "encodings.txt" ((encodings ++ withEuro).map fun (name, codes) => encodingLine name codes)

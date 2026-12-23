import Spell.Affix
import Spell.Conversion
import Spell.Encoding
import Spell.Letters

/-!
# Affix files

An affix file (`.aff`) has the grammar of a language: the affixes, how words come together in compounds, and hints for
suggestions. The manual page `hunspell(5)` describes the format.
-/

namespace Spell

/-- Where a word is broken so that its parts can be looked up. -/
structure BreakPoint where
  text : String
  isAtStart : Bool := false
  isAtEnd : Bool := false
deriving Inhabited

/-- How often a word with some flag can come at a place in a compound. -/
inductive Repetition where
  | once | maybe | anyNumber
deriving Inhabited, BEq

/-- A boundary in a compound that is not allowed. -/
structure BoundaryPattern where
  /-- How the word before the boundary ends. Nothing is asked about a word with an affix if `isBare` is set. -/
  before : String
  beforeFlag? : Option Flag := none
  isBare : Bool := false
  after : String
  afterFlag? : Option Flag := none
deriving Inhabited

/-- What to try first for a word that is wrong. -/
structure Replacement where
  pattern : Letters
  isAtStart : Bool := false
  isAtEnd : Bool := false
  text : Letters
deriving Inhabited

/-- What an affix file says. The options have the names of the manual page as far as it goes. -/
structure Grammar where
  flagFormat : FlagFormat := .byte
  aliases : Array FlagSet := #[]
  alphabet : Alphabet := {}
  isHungarian : Bool := false
  ignored : List Char := []
  input : Conversion := {}
  output : Conversion := {}
  breaks : Array BreakPoint := #[{ text := "-" }, { text := "-", isAtStart := true }, { text := "-", isAtEnd := true }]
  prefixes : AffixTable := {}
  suffixes : AffixTable := {}
  hasComplexPrefixes : Bool := false
  isFullStrip : Bool := false
  checksSharps : Bool := false
  forbiddenWord? : Option Flag := none
  keepCase? : Option Flag := none
  needAffix? : Option Flag := none
  circumfix? : Option Flag := none
  noSuggest? : Option Flag := none
  substandard? : Option Flag := none
  compoundRules : Array (List (Flag × Repetition)) := #[]
  compoundMin : Nat := 3
  compoundWordMax? : Option Nat := none
  compoundFlag? : Option Flag := none
  compoundBegin? : Option Flag := none
  compoundMiddle? : Option Flag := none
  compoundEnd? : Option Flag := none
  compoundPermit? : Option Flag := none
  compoundForbid? : Option Flag := none
  compoundRoot? : Option Flag := none
  onlyInCompound? : Option Flag := none
  forceUpperCase? : Option Flag := none
  hasMoreCompoundSuffixes : Bool := false
  checksDup : Bool := false
  checksReplacements : Bool := false
  checksCase : Bool := false
  checksTriple : Bool := false
  simplifiesTriple : Bool := false
  boundaryPatterns : Array BoundaryPattern := #[]
  maxSyllables : Nat := 0
  vowels : List Char := []
  replacements : Array Replacement := #[]
  related : Array (Array (Array Char)) := #[]
  tryCharacters : List Char := []
  hasNoSplits : Bool := false
deriving Inhabited

namespace Grammar

/-! ## Reading -/

/-- Splits a line at spaces and tabs. -/
def fields (line : ByteArray) : List ByteArray :=
  let isBlank (byte : UInt8) : Bool := byte == 32 || byte == 9 || byte == 13
  let (fields, start?) := line.size.fold (init := (#[], none)) fun k _ (fields, start?) =>
    match isBlank line[k], start? with
    | true, some start => (fields.push (line.extract start k), none)
    | false, none => (fields, some k)
    | _, _ => (fields, start?)
  (start?.elim fields fun start => fields.push (line.extract start line.size)).toList

/-- Splits a file into lines. -/
def lines (file : ByteArray) : Array ByteArray :=
  let (lines, start) := file.size.fold (init := (#[], 0)) fun k _ (lines, start) =>
    if file[k] == 10 then (lines.push (file.extract start k), k + 1) else (lines, start)
  if start < file.size then lines.push (file.extract start file.size) else lines

/-- Takes the mark away that some files in UTF-8 start with. -/
def withoutMark (file : ByteArray) : ByteArray :=
  if file.extract 0 3 == ⟨#[0xEF, 0xBB, 0xBF]⟩ then file.extract 3 file.size else file

def text (bytes : ByteArray) : String :=
  (String.fromUTF8? bytes).getD (.ofList (bytes.toList.map fun byte => .ofNat byte.toNat))

def number (bytes : ByteArray) : Nat :=
  (text bytes).toNat?.getD 0

/-- Splits what is before a slash from the flags after it. A slash with a backslash before it is part of the text. -/
def splitFlags (field : ByteArray) : ByteArray × Option ByteArray :=
  let slash? := field.size.fold (init := none) fun k _ slash? =>
    if slash?.isNone && field[k] == '/'.toUInt8 && k > 0 && field[k - 1]? != some '\\'.toUInt8 then some k else slash?
  match slash? with
  | some slash => (field.extract 0 slash, some (field.extract (slash + 1) field.size))
  | none => (field, none)

/-- The same for something that can be empty. A word cannot, so there a slash at the start is part of it. -/
private def splitAnyFlags (field : ByteArray) : ByteArray × Option ByteArray :=
  if field[0]? == some '/'.toUInt8 then (⟨#[]⟩, some (field.extract 1 field.size)) else splitFlags field

/-- Reads the flags of a word or an affix, or the number of an alias for them. -/
def readFlags (grammar : Grammar) (field : ByteArray) : FlagSet :=
  if grammar.aliases.isEmpty then grammar.flagFormat.read field
  else (grammar.aliases[number field - 1]?).getD {}

/-- Leaves out the characters that do not count. -/
def withoutIgnored (grammar : Grammar) (word : String) : String :=
  if grammar.ignored.isEmpty then word else .ofList (word.toList.filter fun c => !grammar.ignored.contains c)

private def readAffix (grammar : Grammar) (isPrefix : Bool) (flag : Flag) (crosses : Bool) (strip affix condition : ByteArray) :
    Grammar :=
  let clean (field : ByteArray) : String := if text field == "0" then "" else grammar.withoutIgnored (text field)
  let (affix, flags?) := splitAnyFlags affix
  match Condition.read? (text condition).toList with
  | none => grammar
  | some condition =>
    let rule : Affix := {
      flag, crosses
      strip := clean strip
      text := clean affix
      flags := flags?.elim {} grammar.readFlags
      condition := if isPrefix then condition else condition.reverse }
    let path := rule.text.toUTF8.toList
    if isPrefix then { grammar with prefixes := grammar.prefixes.insert path rule }
    else { grammar with suffixes := grammar.suffixes.insert path.reverse rule }

private def readCompoundRule (grammar : Grammar) (field : ByteArray) : List (Flag × Repetition) :=
  let flags := match (text field).toList with
    | '(' :: _ => groups field.toList.length field.toList
    | _ => match grammar.flagFormat with
      | .character => (text field).toList.map fun c => ByteArray.mk (String.singleton c).toUTF8.data
      | _ => field.toList.map fun byte => ⟨#[byte]⟩
  go flags
where
  groups : Nat → List UInt8 → List ByteArray
    | 0, _ | _, [] => []
    | fuel + 1, byte :: rest =>
      if byte == '('.toUInt8 then
        let inside := rest.takeWhile (· != ')'.toUInt8)
        ⟨inside.toArray⟩ :: groups fuel (rest.drop (inside.length + 1))
      else ⟨#[byte]⟩ :: groups fuel rest
  go : List ByteArray → List (Flag × Repetition)
    | [] => []
    | field :: rest =>
      match grammar.flagFormat.readOne? field with
      | none => go rest
      | some flag => match rest with
        | next :: rest =>
          if next.data == #['*'.toUInt8] then (flag, .anyNumber) :: go rest
          else if next.data == #['?'.toUInt8] then (flag, .maybe) :: go rest
          else (flag, .once) :: go (next :: rest)
        | [] => [(flag, .once)]

private def readBreak (field : ByteArray) : BreakPoint :=
  let characters := (text field).toList
  if characters.length > 1 && characters.head? == some '^' then { text := .ofList characters.tail, isAtStart := true }
  else if characters.length > 1 && characters.getLast? == some '$' then { text := .ofList characters.dropLast, isAtEnd := true }
  else { text := text field }

/-- Reads what to try in place of something. An underscore stands for a space. -/
def readReplacement (pattern replacement : String) : Replacement :=
  let characters := pattern.toList
  let isAtStart := characters.head? == some '^'
  let characters := if isAtStart then characters.tail else characters
  let isAtEnd := characters.getLast? == some '$'
  let characters := if isAtEnd then characters.dropLast else characters
  let spaces (c : Char) : Char := if c == '_' then ' ' else c
  { pattern := (characters.map spaces).toArray, isAtStart, isAtEnd, text := (replacement.toList.map spaces).toArray }

/-- Reads a line of letters that belong together. Several between parentheses count as one. -/
private def readRelated (field : ByteArray) : Array (Array Char) :=
  go (text field).length (text field).toList
where
  go : Nat → List Char → Array (Array Char)
    | 0, _ | _, [] => #[]
    | fuel + 1, '(' :: rest =>
      let inside := rest.takeWhile (· != ')')
      #[inside.toArray] ++ go fuel (rest.drop (inside.length + 1))
    | fuel + 1, c :: rest => #[#[c]] ++ go fuel rest

private def readBoundary (grammar : Grammar) (before after : ByteArray) : BoundaryPattern :=
  let (before, beforeFlags?) := splitAnyFlags before
  let (after, afterFlags?) := splitAnyFlags after
  { before := if text before == "0" then "" else text before
    isBare := text before == "0"
    beforeFlag? := beforeFlags?.bind grammar.flagFormat.readOne?
    after := text after
    afterFlag? := afterFlags?.bind grammar.flagFormat.readOne? }

/-- What has been read so far. -/
private structure Reading where
  grammar : Grammar := {}
  /-- The tables whose first line, with the number of the others, is over. -/
  tables : List String := []
  /-- The classes of affixes whose first line is over, whether they are prefixes, and whether they go with others. -/
  classes : List (Bool × Flag × Bool) := []

private def readLine (reading : Reading) (line : ByteArray) : Reading :=
  let grammar := reading.grammar
  let set (grammar : Grammar) : Reading := { reading with grammar }
  let flag? (field : ByteArray) : Option Flag := grammar.flagFormat.readOne? field
  /- A line of a table, unless it is the first one. -/
  let row (name : String) (read : Unit → Grammar) : Reading :=
    if reading.tables.contains name then set (read ()) else { reading with tables := name :: reading.tables }
  match fields line with
  | [] => reading
  | name :: arguments =>
    let name := text name
    match name, arguments with
    | "PFX", flag :: rest | "SFX", flag :: rest =>
      let isPrefix := name == "PFX"
      match flag? flag with
      | none => reading
      | some flag =>
        match rest with
        | strip :: affix :: rest =>
          let isFirst := ["Y", "N"].contains (text strip) && affix[0]?.any fun byte => byte >= 48 && byte <= 57
          if isFirst then { reading with classes := (isPrefix, flag, text strip == "Y") :: reading.classes } else
          match reading.classes.find? fun (isPrefix', flag', _) => isPrefix' == isPrefix && flag' == flag with
          | some (_, _, crosses) =>
            set (readAffix grammar isPrefix flag crosses strip affix (rest.headD ⟨#['.'.toUInt8]⟩))
          | none => reading
        | _ => reading
    | "FLAG", format :: _ =>
      match text format with
      | "long" => set { grammar with
          flagFormat := if grammar.flagFormat == .character then .characterPair else .bytePair }
      | "num" => set { grammar with flagFormat := .number }
      | "UTF-8" => set { grammar with flagFormat := .character }
      | _ => reading
    | "LANG", language :: _ =>
      let language := (text language).takeWhile (· != '_')
      set { grammar with
        alphabet := { hasDotlessI := ["tr", "az", "crh"].contains language.toString }
        isHungarian := language == "hu".toSlice }
    | "IGNORE", characters :: _ => set { grammar with ignored := (text characters).toList }
    | "COMPLEXPREFIXES", _ => set { grammar with hasComplexPrefixes := true }
    | "FULLSTRIP", _ => set { grammar with isFullStrip := true }
    | "CHECKSHARPS", _ => set { grammar with checksSharps := true }
    | "COMPOUNDMORESUFFIXES", _ => set { grammar with hasMoreCompoundSuffixes := true }
    | "CHECKCOMPOUNDDUP", _ => set { grammar with checksDup := true }
    | "CHECKCOMPOUNDREP", _ => set { grammar with checksReplacements := true }
    | "CHECKCOMPOUNDCASE", _ => set { grammar with checksCase := true }
    | "CHECKCOMPOUNDTRIPLE", _ => set { grammar with checksTriple := true }
    | "SIMPLIFIEDTRIPLE", _ => set { grammar with simplifiesTriple := true }
    | "NOSPLITSUGS", _ => set { grammar with hasNoSplits := true }
    | "FORBIDDENWORD", flag :: _ => set { grammar with forbiddenWord? := flag? flag }
    | "KEEPCASE", flag :: _ => set { grammar with keepCase? := flag? flag }
    | "NEEDAFFIX", flag :: _ | "PSEUDOROOT", flag :: _ => set { grammar with needAffix? := flag? flag }
    | "CIRCUMFIX", flag :: _ => set { grammar with circumfix? := flag? flag }
    | "NOSUGGEST", flag :: _ => set { grammar with noSuggest? := flag? flag }
    | "SUBSTANDARD", flag :: _ => set { grammar with substandard? := flag? flag }
    | "COMPOUNDFLAG", flag :: _ => set { grammar with compoundFlag? := flag? flag }
    | "COMPOUNDBEGIN", flag :: _ => set { grammar with compoundBegin? := flag? flag }
    | "COMPOUNDMIDDLE", flag :: _ => set { grammar with compoundMiddle? := flag? flag }
    | "COMPOUNDEND", flag :: _ => set { grammar with compoundEnd? := flag? flag }
    | "COMPOUNDPERMITFLAG", flag :: _ => set { grammar with compoundPermit? := flag? flag }
    | "COMPOUNDFORBIDFLAG", flag :: _ => set { grammar with compoundForbid? := flag? flag }
    | "COMPOUNDROOT", flag :: _ => set { grammar with compoundRoot? := flag? flag }
    | "ONLYINCOMPOUND", flag :: _ => set { grammar with onlyInCompound? := flag? flag }
    | "FORCEUCASE", flag :: _ => set { grammar with forceUpperCase? := flag? flag }
    | "COMPOUNDMIN", least :: _ => set { grammar with compoundMin := max 1 (number least) }
    | "COMPOUNDWORDMAX", most :: _ => set { grammar with compoundWordMax? := some (number most) }
    | "COMPOUNDSYLLABLE", most :: vowels :: _ =>
      set { grammar with maxSyllables := number most, vowels := (text vowels).toList }
    | "TRY", characters :: _ => set { grammar with tryCharacters := (text characters).toList }
    | "AF", flags :: _ => row name fun _ => { grammar with aliases := grammar.aliases.push (grammar.flagFormat.read flags) }
    | "ICONV", pattern :: replacement :: _ => row name fun _ =>
      { grammar with input := grammar.input.add (text pattern) (text replacement) }
    | "OCONV", pattern :: replacement :: _ => row name fun _ =>
      { grammar with output := grammar.output.add (text pattern) (text replacement) }
    | "BREAK", point :: _ =>
      if reading.tables.contains name then set { grammar with breaks := grammar.breaks.push (readBreak point) }
      else { reading with tables := name :: reading.tables, grammar := { grammar with breaks := #[] } }
    | "COMPOUNDRULE", rule :: _ => row name fun _ =>
      { grammar with compoundRules := grammar.compoundRules.push (readCompoundRule grammar rule) }
    | "CHECKCOMPOUNDPATTERN", before :: after :: _ => row name fun _ =>
      { grammar with boundaryPatterns := grammar.boundaryPatterns.push (readBoundary grammar before after) }
    | "REP", pattern :: replacement :: _ => row name fun _ =>
      { grammar with replacements := grammar.replacements.push (readReplacement (text pattern) (text replacement)) }
    | "MAP", letters :: _ => row name fun _ => { grammar with related := grammar.related.push (readRelated letters) }
    | "MAP", _ | "AF", _ | "ICONV", _ | "OCONV", _ | "BREAK", _ | "COMPOUNDRULE", _ | "CHECKCOMPOUNDPATTERN", _ | "REP", _ =>
      { reading with tables := name :: reading.tables }
    | _, _ => reading

/-- The encoding that an affix file names. -/
def encodingOf (file : ByteArray) : Except String Encoding :=
  let name? := (lines (withoutMark file)).findSome? fun line =>
    match fields line with
    | name :: encoding :: _ => if text name == "SET" then some (text encoding) else none
    | _ => none
  let name := name?.getD "ISO8859-1"
  match Encoding.ofName? name with
  | some encoding => .ok encoding
  | none => .error s!"unknown encoding {name}"

/-- Reads an affix file. -/
def read (encoding : Encoding) (file : ByteArray) : Grammar :=
  let format : FlagFormat := match encoding with
    | .utf8 => .byte
    | .oneByte _ => .character
  let { grammar, .. } := (lines (encoding.decode (withoutMark file))).foldl readLine { grammar := { flagFormat := format } }
  { grammar with prefixes := grammar.prefixes.withNeighbors, suffixes := grammar.suffixes.withNeighbors }

end Grammar

end Spell

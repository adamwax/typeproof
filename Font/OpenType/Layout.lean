import Font.OpenType.Tables

/-! The tables `GSUB` and `GPOS`, which say how glyphs are replaced and moved, and `GDEF`, which sorts the glyphs for
them. -/

namespace Font.OpenType

open Pdf (word16 word32 signed16)

/-! What a glyph is, and what became of it. The lower values are also those by which lookups pass over glyphs. -/

namespace GlyphProps

def base : UInt16 := 0x02
def ligature : UInt16 := 0x04
def mark : UInt16 := 0x08
def substituted : UInt16 := 0x10
def ligated : UInt16 := 0x20
def multiplied : UInt16 := 0x40
/-- What stays when a glyph is replaced. -/
def kept : UInt16 := substituted ||| ligated ||| multiplied
/-- The class of a mark, for lookups that only see marks of one class. -/
def markClass : UInt16 := 0xFF00

end GlyphProps

/-- The table `GDEF`. -/
structure Definitions where
  data : ByteArray
  hasClasses : Bool
  classes : Nat
  markClasses : Nat
  /-- The lists of marks that lookups may choose from. -/
  markSets : Array Nat

namespace Definitions

/-- The lengths of `GDEF`, `GSUB` and `GPOS` in fonts whose `GDEF` is known to be wrong: Times New Roman, Tahoma,
Courier New, Microsoft Himalaya, Cantarell and Padauk, in certain versions. -/
private def wrong : Array (Nat × Nat × Nat) := #[
  (442, 2874, 42038), (430, 2874, 40662), (442, 2874, 39116), (430, 2874, 39374), (490, 3046, 41638), (478, 3046, 41902),
  (898, 12554, 46470), (910, 12566, 47732), (928, 23298, 59332), (940, 23310, 60732), (964, 23836, 60072),
  (976, 23832, 61456), (994, 24474, 60336), (1006, 24470, 61740), (1006, 24576, 61346), (1018, 24572, 62828),
  (1006, 24576, 61352), (1018, 24572, 62834), (832, 7324, 47162), (844, 7302, 45474), (180, 13054, 7254),
  (192, 12638, 7254), (192, 12690, 7254), (188, 248, 3852), (188, 264, 3426), (1058, 47032, 11818), (1046, 47030, 12600),
  (1058, 71796, 16770), (1046, 71790, 17862), (1046, 71788, 17112), (1058, 71794, 17514), (1330, 109904, 57938),
  (1330, 109904, 58972), (1004, 59092, 14836), (588, 5078, 14418), (588, 5078, 14238), (894, 17162, 33960),
  (894, 17154, 34472), (816, 7868, 17052), (816, 7868, 17138)]

/-- Reads `GDEF` from its position. `lengths` are those of `GDEF`, `GSUB` and `GPOS`. -/
def read (data : ByteArray) (position : Nat) (lengths : Nat × Nat × Nat) : Definitions :=
  let position := if wrong.contains lengths then data.size else position
  let version := word32 data position
  let sets := if version ≥ 0x00010002 then follow data position (position + 12) else data.size
  { data
    hasClasses := word16 data (position + 4) != 0
    classes := follow data position (position + 4)
    markClasses := follow data position (position + 10)
    markSets := .ofFn (n := if word16 data sets == 1 then word16 data (sets + 2) else 0) fun i =>
      follow32 data sets (sets + 4 + 4 * i) }

def props (definitions : Definitions) (glyph : GlyphId) : UInt16 :=
  let { data, classes, markClasses, .. } := definitions
  match classOf data classes glyph with
  | 1 => GlyphProps.base
  | 2 => GlyphProps.ligature
  | 3 => GlyphProps.mark ||| (classOf data markClasses glyph).toUInt16 <<< 8
  | _ => 0

end Definitions

/-- What a part of a lookup does. -/
inductive Action where
  /-- Replace a glyph by another, by several, or by one to choose from several. -/
  | single | multiple | alternate
  /-- Replace several glyphs by one. -/
  | ligature
  /-- Replace a glyph by another, going from the end of the text to its start. -/
  | reverse
  /-- Move a glyph, or two that follow each other. -/
  | adjust | pair
  /-- Join the end of one glyph to the start of the next. -/
  | cursive
  /-- Put a mark on a letter, on a part of a ligature, or on another mark. -/
  | markToBase | markToLigature | markToMark
  /-- Apply other lookups to glyphs in a row, or in a row between certain others. -/
  | context | chain
deriving BEq, Inhabited, Repr

/-- A part of a lookup. The first one to apply to a glyph ends the lookup there. -/
structure Subtable where
  action : Action
  position : Nat
  format : Nat
  /-- The position of the list of glyphs that it may apply to. -/
  coverage : Nat
  digest : Digest
deriving Inhabited

/-! The bits by which a lookup says what it passes over. -/

namespace LookupFlag

def rightToLeft : UInt32 := 1
def ignored : UInt32 := 0x0E
def ignoreMarks : UInt32 := 0x08
/-- See only the marks of the set whose number is in the upper two bytes. -/
def useMarkSet : UInt32 := 0x10
/-- See only the marks of this class. -/
def markClass : UInt32 := 0xFF00

end LookupFlag

structure Lookup where
  /-- Flags in the lower two bytes, the number of a set of marks in the upper two. -/
  props : UInt32
  subtables : Array Subtable
  digest : Digest
  isReverse : Bool
deriving Inhabited

namespace Lookup

private def action? (isPositioning : Bool) (kind : Nat) : Option Action :=
  if isPositioning then
    #[Action.adjust, .pair, .cursive, .markToBase, .markToLigature, .markToMark, .context, .chain][kind - 1]?
  else
    match kind with
    | 8 => some .reverse
    | _ => #[Action.single, .multiple, .alternate, .ligature, .context, .chain][kind - 1]?

/-- Reads a part of a lookup, unless it's of an unknown kind. -/
private def subtable? (data : ByteArray) (isPositioning : Bool) (position kind : Nat) : Option Subtable := do
  let extension := if isPositioning then 9 else 7
  let (position, kind) := if kind != extension then (position, kind)
    else (follow32 data position (position + 4), word16 data (position + 2))
  let action ← action? isPositioning kind
  let format := word16 data position
  guard (0 < format && format ≤ formats action)
  let coverage := match action, format with
    | .context, 3 => follow data position (position + 6)
    | .chain, 3 => follow data position (position + 6 + 2 * word16 data (position + 2))
    | _, _ => follow data position (position + 2)
  return { action, position, format, coverage, digest := .ofCoverage data coverage }
where
  formats : Action → Nat
    | .single | .adjust | .pair => 2
    | .context | .chain => 3
    | _ => 1

def read (data : ByteArray) (isPositioning : Bool) (position markSets : Nat) : Lookup :=
  let kind := word16 data position
  let count := word16 data (position + 4)
  let subtables := (Array.range count).filterMap fun i =>
    subtable? data isPositioning (follow data position (position + 6 + 2 * i)) kind
  let flags := word16 data (position + 2)
  let markSet := word16 data (position + 6 + 2 * count)
  { subtables
    props := if flags.toUInt32 &&& LookupFlag.useMarkSet == 0 then flags.toUInt32
      else if markSet < markSets then flags.toUInt32 ||| markSet.toUInt32 <<< 16
      else flags.toUInt32 &&& ~~~LookupFlag.useMarkSet
    digest := subtables.foldl (init := {}) fun digest subtable => digest.union subtable.digest
    isReverse := subtables[0]?.any (·.action == .reverse) }

end Lookup

/-- The table `GSUB` or `GPOS`: features for scripts and languages, each of them made of lookups. -/
structure FeatureTable where
  data : ByteArray
  isPresent : Bool
  scripts : Nat
  features : Nat
  lookups : Array (Thunk Lookup)
  /-- Features that others stand in for while a variable font has its default shape. -/
  replaced : Array (Nat × Nat)

namespace FeatureTable

/-- Reads the table from its position. -/
def read (data : ByteArray) (position : Nat) (isPositioning : Bool) (markSets : Nat) : FeatureTable :=
  let version := word32 data position
  let isPresent := version / 65536 == 1
  let position := if isPresent then position else data.size
  let lookups := follow data position (position + 8)
  { data, isPresent
    scripts := follow data position (position + 4)
    features := follow data position (position + 6)
    lookups := .ofFn (n := word16 data lookups) fun i => .mk fun _ =>
      .read data isPositioning (follow data lookups (lookups + 2 + 2 * i)) markSets
    replaced := if version % 65536 == 0 then #[] else replacements (follow32 data position (position + 10)) }
where
  replacements (table : Nat) : Array (Nat × Nat) :=
    let record (i : Nat) : Nat := table + 8 + 8 * i
    match (List.range (min (word32 data (table + 4)) data.size)).find? fun i => holds (follow32 data table (record i)) with
    | none => #[]
    | some i =>
      let table := follow32 data table (record i + 4)
      .ofFn (n := word16 data (table + 4)) fun i =>
        (word16 data (table + 6 + 6 * i), follow32 data table (table + 8 + 6 * i))
  /-- Whether all conditions hold for the font's default shape, where every axis is at 0. -/
  holds (set : Nat) : Bool :=
    (List.range (word16 data set)).all fun i =>
      let condition := follow32 data set (set + 2 + 4 * i)
      word16 data condition == 1 && signed16 data (condition + 4) ≤ 0 && 0 ≤ signed16 data (condition + 6)

/-- The tags in a list of scripts, languages or features. -/
def tags (table : FeatureTable) (list : Nat) : Array Tag :=
  .ofFn (n := word16 table.data list) fun i => (word32 table.data (list + 2 + 6 * i)).toUInt32

/-- The position of what a list has for a tag. Offsets in the list are seen from `base`. -/
private def find? (table : FeatureTable) (base list : Nat) (tag : Tag) : Option Nat := do
  let record (i : Nat) : Nat := list + 2 + 6 * i
  let i ← search? (word16 table.data list) fun i =>
    let listed := word32 table.data (record i)
    locate tag.toNat listed listed
  return follow table.data base (record i + 4)

def script? (table : FeatureTable) (tag : Tag) : Option Nat :=
  table.find? table.scripts table.scripts tag

/-- The tags of all scripts, in the table's order. -/
def scriptTags (table : FeatureTable) : Array Tag := table.tags table.scripts

/-- The languages that the script with a number in `scriptTags` has something of its own for. -/
def languageTags (table : FeatureTable) (script : Nat) : Array Tag :=
  let { data, scripts, .. } := table
  if script < word16 data scripts then table.tags (follow data scripts (scripts + 6 + 6 * script) + 2) else #[]

/-- What a table has for a script and a language. -/
structure Part where
  /-- The script's name in the table, or 0 if there is nothing for it. -/
  script : Tag
  /-- Whether the script is one of those asked for, and not one that stands in for others. -/
  isFound : Bool
  position : Nat
deriving Inhabited

/-- Finds the part for the first of some scripts that the font has, or else that for all scripts. There it takes the
first of the languages that the script knows, or else what's for all languages. -/
def choose (table : FeatureTable) (scripts languages : Array Tag) : Part :=
  let first (tags : Array Tag) : Option (Tag × Nat) := tags.findSome? fun tag => (table.script? tag).map (tag, ·)
  let ofScript (script : Tag) (position : Nat) (isFound : Bool) : Part :=
    { script, isFound
      position := match (languages.push (tag "dflt")).findSome? (table.find? position (position + 2)) with
        | some position => position
        | none => follow table.data position position }
  match first scripts with
  | some (script, position) => ofScript script position true
  | none =>
    match first #[tag "DFLT", tag "dflt", tag "latn"] with
    | some (script, position) => ofScript script position false
    | none => { script := 0, isFound := false, position := table.data.size }

/-- The tag of a feature by its number, and its lookups. -/
def featureTag (table : FeatureTable) (feature : Nat) : Tag :=
  if feature < word16 table.data table.features then (word32 table.data (table.features + 2 + 6 * feature)).toUInt32
  else 0

def featureLookups (table : FeatureTable) (feature : Nat) : Array Nat :=
  let { data, features, .. } := table
  let position := match table.replaced.find? (·.1 == feature) with
    | some (_, position) => position
    | none => if feature < word16 data features then follow data features (features + 6 + 6 * feature) else data.size
  .ofFn (n := word16 data (position + 2)) fun i => word16 data (position + 4 + 2 * i)

/-- The features of a part by their tags. -/
def partFeatures (table : FeatureTable) (part : Part) : Array (Tag × Nat) :=
  .ofFn (n := word16 table.data (part.position + 4)) fun i =>
    let feature := word16 table.data (part.position + 6 + 2 * i)
    (table.featureTag feature, feature)

/-- The tags of the features that a script and a language have. There are none if the table doesn't have both of them. The
language 0 stands for all that a script has nothing of its own for. -/
def featureTags (table : FeatureTable) (script language : Tag) : Array Tag :=
  let position? : Option Nat := do
    let script ← table.script? script
    let language? := table.find? script (script + 2)
    if language != 0 then language? language else (language? (tag "dflt")).or (some (follow table.data script script))
  position?.elim #[] fun position => (table.partFeatures { script, isFound := true, position }).map (·.1)

/-- The number of the feature that applies whether it's asked for or not. -/
def required? (table : FeatureTable) (part : Part) : Option Nat :=
  match word16 table.data (part.position + 2) with
  | 0xFFFF => none
  | feature => if part.position < table.data.size then some feature else none

/-- The first feature with a tag, whatever its script. -/
def feature? (table : FeatureTable) (tag : Tag) : Option Nat :=
  (List.range (word16 table.data table.features)).find? (table.featureTag · == tag)

end FeatureTable

end Font.OpenType

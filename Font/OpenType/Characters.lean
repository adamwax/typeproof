import Font.OpenType.CharacterTable
import Font.OpenType.Identifiers
import Pdf.Encoding
import Std.Data.HashMap

/-!
What shaping needs to know about characters. The files in `characters` have the data of Unicode 17, and the
parts that characters play in syllables, as HarfBuzz 12.3.2 has put them together.
-/

namespace Font.OpenType

/-- Unicode's general categories. -/
enumeration Category where
  cc cf cn co cs ll lm lo lt lu mc me mn nd nl no pc pd pe pf pi po ps sc sk sm so zl zp zs

def Category.isMark : Category → Bool
  | mc | me | mn => true
  | _ => false

/-- How a character joins its neighbours in scripts like Arabic. -/
enumeration Joining where
  none left right dual alaph dalath transparent unknown

/-- The parts of a syllable in the scripts of India, Cambodia and Myanmar. -/
enumeration IndicPart where
  x c v n h zwnj zwj m sm a placeholder dottedCircle rs mPst repha ra cm symbol cs vAbv vBlw vPre vPst robatic
  xGroup yGroup asat mh mr mw my pt vs ml smPst

/-- Where the parts of an Indic syllable go, from left to right. -/
enumeration IndicPlace where
  start raToBecomeReph preM preC baseC afterMain aboveC beforeSub belowC afterSub beforePost postC afterPost
  smvd «end»

/-- The parts of a syllable in the scripts that share the Universal Shaping Engine. -/
enumeration UniversalPart where
  o b n gb cgj sub h hn zwnj wj r vPre vmPre fAbv fBlw fPst mAbv mBlw mPst mPre cmAbv cmBlw vAbv vBlw vPst
  vmAbv vmBlw vmPst smAbv smBlw cs is fmAbv fmBlw fmPst sk g j sb se hvm hm hr rk

/-- What many characters have in common. -/
structure Traits where
  category : Category
  /-- The class that puts a combining mark in its place among others. HarfBuzz numbers some of them differently from
  Unicode, so that the marks come in the order that fonts expect. -/
  combining : UInt8
  /-- The script, by its name in ISO 15924. -/
  script : Tag
  joining : Joining
  indicPart : IndicPart
  indicPlace : IndicPlace
  universalPart : UniversalPart
  /-- Whether it can be part of an emoji with others. -/
  isPictographic : Bool
  /-- Whether nothing is to be seen of it when the font has no glyph for it. -/
  isIgnorable : Bool
deriving Inhabited

namespace Characters

/-- All scripts, by their names in ISO 15924. -/
def scripts : Thunk (Array Tag) := .mk fun _ => (Pdf.words (include_str "characters/scripts.txt")).map tag

private structure Table where
  /-- The first character of each run of characters with the same traits. -/
  starts : Array UInt32
  traits : Array Traits

private def table : Thunk Table := .mk fun _ =>
  let scripts := scripts.get
  let kinds := (rows (include_str "characters/traits.txt") 9).map fun (row : Array UInt32) =>
    let pick {α} [Inhabited α] (values : Array α) (column : Nat) : α := values[row[column]!.toNat]!
    { category := pick Category.all 0, combining := row[1]!.toUInt8, script := pick scripts 2
      joining := pick Joining.all 3, indicPart := pick IndicPart.all 4, indicPlace := pick IndicPlace.all 5
      universalPart := pick UniversalPart.all 6, isPictographic := row[7]! == 1
      isIgnorable := row[8]! == 1 : Traits }
  let runs := rows (include_str "characters/runs.txt") 2
  { starts := runs.map (·[0]!), traits := runs.map fun run => kinds[run[1]!.toNat]! }

end Characters

/-- What is known about a character. -/
def traits (char : UInt32) : Traits :=
  let { starts, traits } := Characters.table.get
  traits[lastUpTo starts char]!

private def decompositions : Thunk (Std.HashMap UInt32 (UInt32 × UInt32) × Std.HashMap (UInt32 × UInt32) UInt32) :=
  .mk fun _ =>
    (Characters.rows (include_str "characters/parts.txt") 4).foldl (init := ({}, {})) fun (parts, wholes) row =>
      let (whole, pair) := (row[0]!, row[1]!, row[2]!)
      (parts.insert whole pair, if row[3]! == (1 : UInt32) then wholes.insert pair whole else wholes)

/-- The two characters that `char` stands for by Unicode's canonical decomposition. When it stands for a single
one, the second is 0. -/
def decompose? (char : UInt32) : Option (UInt32 × UInt32) :=
  let syllable := char - 0xAC00
  if syllable < 11172 then
    if syllable % 28 == 0 then some (0x1100 + syllable / 588, 0x1161 + syllable % 588 / 28)
    else some (char - syllable % 28, 0x11A7 + syllable % 28)
  else decompositions.get.1[char]?

/-- The character that Unicode's canonical composition makes of two. -/
def compose? (first second : UInt32) : Option UInt32 :=
  let syllable := first - 0xAC00
  if syllable < 11172 && syllable % 28 == 0 && second - 0x11A8 < 27 then
    some (first + (second - 0x11A7))
  else if first - 0x1100 < 19 && second - 0x1161 < 21 then
    some (0xAC00 + (first - 0x1100) * 588 + (second - 0x1161) * 28)
  else decompositions.get.2[(first, second)]?

end Font.OpenType

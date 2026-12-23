import Font.OpenType.Features
import Font.OpenType.Spelling

/-! What is particular to the way a script is written, beside the features that all scripts share. -/

namespace Font.OpenType

/-- When marks lose their widths, so that they don't push the letters after them away. -/
inductive MarkWidths where
  | kept
  /-- Before the font places its glyphs. -/
  | droppedFirst
  /-- After it has. -/
  | droppedLast
deriving BEq

/-- A font, with what it has for texts of one kind. -/
structure Setting where
  face : Face
  /-- The script by its name in ISO 15924. -/
  script : Tag
  direction : Direction
  map : FeatureMap

/-- What a shaper does to a text besides applying features. -/
structure Steps where
  /-- Changes the characters, before the font's glyphs are looked up for them. -/
  prepare : Buffer → Buffer := id
  spelling : Spelling := {}
  /-- Picks the glyphs for features that don't apply to all of them, by adding to their masks. -/
  pick : Buffer → Buffer := id
  /-- Follows the features of one of the shaper's stages. -/
  afterStage : Nat → Buffer → Buffer := fun _ => id
  /-- Comes when all glyphs are in place. -/
  finish : Buffer → Buffer := id

structure Shaper where
  /-- The features that it asks for, stage by stage. Those that all scripts share join the last stage. `has` says which
  ones the font has. -/
  stages : (script : Tag) → (has : Tag → Bool) → Array (Array Wish) := fun _ _ => #[#[]]
  /-- What it decides about features whatever else is asked of them. -/
  overrides : Array Wish := #[]
  markWidths : MarkWidths := .droppedLast
  /-- Whether glyphs are also placed for fonts that don't say how. -/
  hasFallback : Bool := true
  /-- The script that `GPOS` must have to be used. -/
  positioningScript? : Option Tag := none
  steps : Setting → Steps := fun _ => {}

end Font.OpenType

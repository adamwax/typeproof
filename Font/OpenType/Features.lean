import Font.OpenType.Face
import Font.OpenType.Lookups

/-! Which features apply to a text, and in which order their lookups do. -/

namespace Font.OpenType

/-- What is asked of a feature. -/
structure Wish where
  tag : Tag
  value : UInt32 := 1
  /-- Whether it applies to all glyphs. Otherwise the shaper picks them. -/
  isGlobal : Bool := true
  /-- Whether the glyphs that it applies to matter even if the font doesn't have it. -/
  hasFallback : Bool := false
  /-- Whether lookups pass over a joiner among the glyphs that they apply to, and over a non-joiner around them. -/
  passesJoiners : Bool := true
  passesNonJoiners : Bool := true
  /-- Whether it's taken from another script or language if this one doesn't have it. -/
  isSoughtEverywhere : Bool := false
  isRandom : Bool := false
  staysInSyllable : Bool := false
  /-- The value for glyphs that the shaper doesn't pick. -/
  others : UInt32 := if isGlobal then value else 0
deriving Inhabited

/-- Names features that apply to all glyphs. In all else they are like the given wish. -/
def Wish.all (names : List String) (like : Wish := { tag := 0 }) : Array Wish :=
  (names.map fun name => { like with tag := OpenType.tag name }).toArray

/-- Names features that only apply to the glyphs that the shaper picks for them. -/
def Wish.some (names : List String) (like : Wish := { tag := 0 }) : Array Wish :=
  (names.map fun name => { like with tag := OpenType.tag name, isGlobal := false, others := 0 }).toArray

/-- A feature with the numbers it has in `GSUB` and `GPOS`, and the bits that say to which glyphs it applies. -/
structure Feature extends Wish where
  /-- When it applies. All features of a stage apply together, in the order of their lookups in the font. -/
  stage : Nat
  inSubstitution : Option Nat
  inPositioning : Option Nat
  mask : UInt32

/-- A lookup, and what the features say that it belongs to. -/
structure PlannedLookup where
  number : Nat
  mask : UInt32
  passesJoiners : Bool := true
  passesNonJoiners : Bool := true
  isRandom : Bool := false
  staysInSyllable : Bool := false

/-- The features of a font that apply to a text. -/
structure FeatureMap where
  /-- The bits that all glyphs start with. -/
  globalMask : UInt32
  /-- In the order of their tags. -/
  features : Array Feature
  /-- The lookups of each stage. -/
  substitutions : Array (Array PlannedLookup)
  positionings : Array PlannedLookup
  /-- Where the features are from. -/
  substitution : FeatureTable.Part
  positioning : FeatureTable.Part
deriving Inhabited

namespace FeatureMap

/-- Puts all that is asked of a feature together. The last wish decides. The first stage that has the feature is when it
applies. -/
private def merge (stages : Array (Array Wish)) : Array (Wish × Nat) :=
  let wishes := (stages.mapIdx fun stage wishes => wishes.map (·, stage)).flatten
  let sorted := wishes.toList.mergeSort (·.1.tag ≤ ·.1.tag)
  sorted.foldl (init := #[]) fun merged (wish, stage) =>
    match merged.back? with
    | some (before, first) =>
      if before.tag != wish.tag then merged.push (wish, stage)
      else
        let both := { before with
          isGlobal := wish.isGlobal
          value := if wish.isGlobal then wish.value else max before.value wish.value
          others := if wish.isGlobal then wish.others else before.others
          hasFallback := before.hasFallback || wish.hasFallback }
        merged.pop.push (both, first)
    | none => #[(wish, stage)]

/-- The bit that all glyphs have. -/
def globalBit : UInt32 := 0x80000000

/-- Finds the wanted features in the font, and gives each of them the bits that it needs for its value. Returns the
bits that all glyphs start with, too. -/
private def pick (wishes : Array (Wish × Nat)) (find : Wish → Option Nat × Option Nat) : UInt32 × Array Feature := Id.run do
  let mut globalMask := globalBit
  let mut features := #[]
  let mut next : UInt32 := 4
  for (wish, stage) in wishes do
    let isSimple := wish.isGlobal && wish.value == 1
    let bits := if isSimple then 0 else min 8 (wish.value.log2 + 1)
    if wish.value == 0 || next + bits ≥ 31 then continue
    let (inSubstitution, inPositioning) := find wish
    if inSubstitution.isNone && inPositioning.isNone && !wish.hasFallback then continue
    if isSimple then features := features.push { wish with stage, inSubstitution, inPositioning, mask := globalBit }
    else
      let mask := (1 <<< (next + bits)) - (1 <<< next)
      features := features.push { wish with stage, inSubstitution, inPositioning, mask }
      globalMask := globalMask ||| ((wish.others <<< next) &&& mask)
      next := next + bits
  return (globalMask, features)

/-- Sorts lookups, and leaves none twice. -/
private def tidy (lookups : Array PlannedLookup) : Array PlannedLookup :=
  (lookups.toList.mergeSort (·.number ≤ ·.number)).foldl (init := #[]) fun merged lookup =>
    match merged.back? with
    | none => #[lookup]
    | some before =>
      if before.number != lookup.number then merged.push lookup
      else merged.pop.push { before with
        mask := before.mask ||| lookup.mask
        passesJoiners := before.passesJoiners && lookup.passesJoiners
        passesNonJoiners := before.passesNonJoiners && lookup.passesNonJoiners }

/-- Finds the features that are wanted at each stage in the given parts of `GSUB` and `GPOS`. -/
def ofStages (face : Face) (substitutionPart positioningPart : FeatureTable.Part) (stages : Array (Array Wish)) :
    FeatureMap :=
  let { substitution, positioning, .. } := face
  let known := (substitution.partFeatures substitutionPart, positioning.partFeatures positioningPart)
  let wishes := merge stages
  let (globalMask, features) := pick wishes fun wish =>
    let find (features : Array (Tag × Nat)) : Option Nat := (features.find? (·.1 == wish.tag)).map (·.2)
    match find known.1, find known.2, wish.isSoughtEverywhere with
    | none, none, true => (substitution.feature? wish.tag, positioning.feature? wish.tag)
    | inSubstitution, inPositioning, _ => (inSubstitution, inPositioning)
  let required := substitution.required? substitutionPart
  let requiredStage := (required.bind fun number =>
    (wishes.find? fun (wish, _) => wish.tag == substitution.featureTag number && wish.value != 0).map (·.2)).getD 0
  let lookups (table : FeatureTable) (number : Option Nat) (planned : PlannedLookup) : Array PlannedLookup :=
    match number with
    | none => #[]
    | some number => (table.featureLookups number).filterMap fun number =>
      if number < table.lookups.size then some { planned with number } else none
  let general : PlannedLookup := { number := 0, mask := globalBit }
  let special (feature : Feature) : PlannedLookup := { feature with number := 0 }
  { globalMask, features, substitution := substitutionPart, positioning := positioningPart
    substitutions := .ofFn (n := stages.size) fun stage =>
      let first := if requiredStage == stage then lookups substitution required general else #[]
      tidy <| features.foldl (init := first) fun all feature =>
        if feature.stage == stage.val then all ++ lookups substitution feature.inSubstitution (special feature) else all
    positionings := tidy <| features.foldl (init := lookups positioning (positioning.required? positioningPart) general)
      fun all feature => all ++ lookups positioning feature.inPositioning (special feature) }

def feature? (map : FeatureMap) (tag : Tag) : Option Feature :=
  map.features.find? (·.tag == tag)

/-- The bits of a feature, or 0 if it doesn't apply. -/
def mask (map : FeatureMap) (tag : Tag) : UInt32 :=
  ((map.feature? tag).map (·.mask)).getD 0

/-- The bit that switches a feature on. -/
def bit (map : FeatureMap) (tag : Tag) : UInt32 :=
  let mask := map.mask tag
  mask &&& (0 - mask)

/-- Whether a feature is wanted that the font doesn't have. -/
def isMissing (map : FeatureMap) (tag : Tag) : Bool :=
  (map.feature? tag).any fun feature => feature.inSubstitution.isNone && feature.inPositioning.isNone

end FeatureMap

/-- Applies lookups one after another. -/
def PlannedLookup.applyAll (lookups : Array PlannedLookup) (face : Face) (isPositioning : Bool) (buffer : Buffer) : Buffer :=
  let table := if isPositioning then face.positioning else face.substitution
  lookups.foldl (init := buffer) fun buffer { number, mask, passesJoiners, passesNonJoiners, isRandom, staysInSyllable } =>
    match table.lookups[number]? with
    | none => buffer
    | some lookup =>
      let context : Context := {
        definitions := face.definitions, table, isPositioning, mask, passesJoiners, passesNonJoiners, isRandom, staysInSyllable }
      context.apply lookup.get buffer

end Font.OpenType

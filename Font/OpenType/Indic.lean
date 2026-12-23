import Font.OpenType.Syllables

/-!
The scripts of India that Unicode had first: Bengali, Devanagari, Gujarati, Gurmukhi, Kannada, Malayalam, Oriya, Tamil
and Telugu.

Each syllable has a base, which is a consonant in its full form. A virama takes the vowel away from a consonant, which
then takes a smaller form before, below or after the base. A vowel sign can stand on any side of the base, and the
letter ra at the start of a syllable becomes a mark at its end, the reph. Texts have all of these in the order in which
they are spoken. Here they get the order in which they are written, first the one that the font's lookups expect, and
then the one that depends on what the lookups have done.
-/

namespace Font.OpenType.Indic

/-- How texts have a reph. -/
private inductive Reph where
  /-- As the letter ra and a virama. -/
  | plain
  /-- With a joiner after them. -/
  | joined
  /-- As a character of its own. -/
  | character
deriving BEq

/-- What is particular to a script. -/
private structure Rules where
  script : Tag
  virama : UInt32
  reph : Reph := .plain
  /-- Where the reph goes. -/
  rephPlace : IndicPlace
  /-- Whether consonants before the base can take the form that they have below it. -/
  lowersFirst : Bool := true
deriving Inhabited

private def allRules : Array Rules := #[
  { script := tag "Deva", virama := 0x094D, rephPlace := .beforePost },
  { script := tag "Beng", virama := 0x09CD, rephPlace := .afterSub },
  { script := tag "Guru", virama := 0x0A4D, rephPlace := .beforeSub },
  { script := tag "Gujr", virama := 0x0ACD, rephPlace := .beforePost },
  { script := tag "Orya", virama := 0x0B4D, rephPlace := .afterMain },
  { script := tag "Taml", virama := 0x0BCD, rephPlace := .afterPost },
  { script := tag "Telu", virama := 0x0C4D, rephPlace := .afterPost, reph := .joined, lowersFirst := false },
  { script := tag "Knda", virama := 0x0CCD, rephPlace := .afterPost, lowersFirst := false },
  { script := tag "Mlym", virama := 0x0D4D, rephPlace := .afterMain, reph := .character }]

open IndicPart Pattern in
private def grammar : Thunk Grammar := .mk fun _ =>
  let joiner : Pattern := zwj ||| zwnj
  let modifier : Pattern := sm ||| smPst
  let consonantModifiers : Pattern := maybe (maybe zwnj ++ rs) ++ maybe (n ++ maybe n)
  let consonant : Pattern := (c ||| ra) ++ maybe zwj ++ consonantModifiers
  let reph : Pattern := ra ++ h ||| repha
  let halfForm : Pattern := maybe joiner ++ h ++ maybe (zwj ++ maybe n)
  let vowelSign : Pattern := many joiner ++ (m ||| maybe modifier ++ mPst) ++ maybe n ++ maybe h
  let tail : Pattern := maybe (maybe joiner ++ modifier ++ maybe modifier ++ maybe zwnj) ++ many a
  let rest : Pattern := many (halfForm ++ consonant) ++ maybe cm ++ (halfForm ||| h ++ zwnj ||| many vowelSign) ++ tail
  let first : Pattern := maybe (repha ||| cs) ++ (consonant ||| placeholder ++ consonantModifiers)
    ||| maybe reph ++ (v ||| dottedCircle) ++ consonantModifiers
  .ofPatterns [
    (first ++ rest ||| maybe reph ++ v ++ consonantModifiers ++ zwj, .whole),
    (symbol ++ maybe n ++ tail ||| smPst, .none),
    (maybe reph ++ consonantModifiers ++ rest, .broken)]

private def isConsonant (glyph : Glyph) : Bool :=
  glyph.isStill [.c, .cs, .ra, .cm, .v, .placeholder, .dottedCircle]

private def isJoiner (glyph : Glyph) : Bool := glyph.isStill [.zwj, .zwnj]

private def isVirama (glyph : Glyph) : Bool := glyph.isStill [.h]

private def isVowelSign (glyph : Glyph) : Bool := glyph.isPart [.m, .mPst]

/-- A feature that the shaper picks glyphs for. -/
private structure Choice where
  mask : UInt32
  /-- Whether the lookups of its stage would change some glyphs. -/
  wouldChange : Array GlyphId → Bool

/-- What a font has for a script. -/
private structure Style where
  rules : Rules
  /-- Whether the font is for the first version of the script's specification. There a consonant comes before the virama
  that changes its form, and later after it. -/
  isOld : Bool
  virama : GlyphId
  rphf : Choice
  pref : Choice
  blwf : Choice
  pstf : Choice
  vatu : Choice
  half : UInt32
  abvf : UInt32
  init : UInt32

private def Style.ofSetting (setting : Setting) : Style :=
  let { face, script, map, .. } := setting
  let rules := (allRules.find? (·.script == script)).getD default
  let isOld := map.substitution.script.toUInt8 != 0x32
  -- Newer fonts name the forms without what is around them.
  let isAlone := !isOld && script != tag "Mlym"
  let choice (name : String) : Choice :=
    let tag := tag name
    let lookups := ((map.feature? tag).bind (map.substitutions[·.stage]?)).getD #[]
    { mask := map.bit tag
      wouldChange := fun glyphs => lookups.any fun { number, .. } =>
        face.substitution.lookups[number]?.any (·.get.wouldApply face.substitution.data glyphs isAlone) }
  { rules, isOld, virama := face.glyph rules.virama
    rphf := choice "rphf", pref := choice "pref", blwf := choice "blwf", pstf := choice "pstf", vatu := choice "vatu"
    half := map.bit (tag "half"), abvf := map.bit (tag "abvf"), init := map.bit (tag "init") }

namespace Style

variable (style : Style)

private def isScript (names : List String) : Bool := names.any (tag · == style.rules.script)

/-- Where a consonant goes, by the forms that the font has for it. Some newer fonts still have them in the old order. -/
private def placeOf (consonant : GlyphId) : IndicPlace :=
  let has (choice : Choice) : Bool :=
    choice.wouldChange #[style.virama, consonant] || choice.wouldChange #[consonant, style.virama]
  if has style.blwf || has style.vatu then .belowC
  else if has style.pstf || has style.pref then .postC
  else .baseC

/-- Finds the base of a syllable, and says whether a reph comes before it. The base is the last consonant that has no
form below or after others. -/
private def findBase (buffer : Buffer) (start stop : Nat) : Nat × Bool :=
  let isAt (i : Nat) (part : IndicPart) : Bool := (buffer.at_ i).isPart [part]
  let isReph (count : Nat) : Bool := style.rphf.wouldChange ((buffer.glyphs.extract start (start + count)).map (·.id))
  let canBeReph := style.rphf.mask != 0 && start + 3 ≤ stop
  let rephLength := match style.rules.reph with
    | .plain => if canBeReph && !isJoiner (buffer.at_ (start + 2)) && isReph 2 then 2 else 0
    | .joined => if canBeReph && isAt (start + 2) .zwj && (isReph 2 || isReph 3) then 2 else 0
    | .character => if isAt start .repha then 1 else 0
  let hasReph := rephLength != 0
  let first := if hasReph then buffer.find (start + rephLength) stop (!isJoiner ·) else start
  let rec search (base : Nat) (hasBelow : Bool) : Nat → Nat
    | 0 => base
    | i + 1 =>
      let glyph := buffer.at_ i
      let isBelow := glyph.isAt .belowC
      if isConsonant glyph then
        if !isBelow && (hasBelow || !glyph.isAt .postC) || i ≤ first then i else search i (hasBelow || isBelow) i
      -- A joiner after a virama asks for a half form, and so everything before it comes before the base.
      else if i ≤ first || start < i && isAt i .zwj && isAt (i - 1) .h then base
      else search base hasBelow i
  let base := search (if hasReph then start else stop) false stop
  -- Without another consonant the letter ra is the base itself.
  (base, hasReph && !(base == start && first ≤ start + 2))

/-- In older fonts the first virama after the base belongs behind the last consonant. -/
private def moveVirama (buffer : Buffer) (base stop : Nat) : Buffer :=
  let virama := buffer.find (base + 1) stop (·.isPart [.h])
  let isKannada := style.isScript ["Knda"]
  match buffer.findLast? (virama + 1) stop fun glyph => isConsonant glyph || isKannada && glyph.isPart [.h] with
  | some last => if (buffer.at_ last).isPart [.h] then buffer else buffer.move virama last
  | none => buffer

/-- Says where each glyph of a syllable goes. -/
private def assignPlaces (buffer : Buffer) (start stop base : Nat) (hasReph : Bool) : Buffer := Id.run do
  let mut buffer := buffer
  for i in [start:base] do
    buffer := buffer.modify i fun glyph => { glyph with place := min IndicPlace.preC.number glyph.place }
  if base < stop then buffer := buffer.modify base (·.putAt .baseC)
  if hasReph then buffer := buffer.modify start (·.putAt .raToBecomeReph)
  if style.isOld then buffer := style.moveVirama buffer base stop
  -- Small signs go with what is before them.
  let mut last := IndicPlace.start.number
  for i in [start:stop] do
    let glyph := buffer.at_ i
    if glyph.isPart [.zwj, .zwnj, .n, .rs, .cm, .h] then
      let mut place := last
      -- But a virama doesn't go with a vowel sign that moves to the left.
      if glyph.isPart [.h] && last == IndicPlace.preM.number then
        if let some other := buffer.findLast? start i (!·.isAt .preM) then place := (buffer.at_ other).place
      buffer := buffer.modify i ({ · with place })
    else if !glyph.isAt .smvd then
      if start < i && glyph.isPart [.mPst] && (buffer.at_ (i - 1)).isPart [.sm] then
        buffer := buffer.modify (i - 1) ({ · with place := glyph.place })
      last := glyph.place
  -- A consonant after the base takes along what is between it and the consonant or vowel sign before it.
  let mut done := base + 1
  for i in [base + 1:stop] do
    let { place, .. } := buffer.at_ i
    if isConsonant (buffer.at_ i) then
      for j in [done:i] do
        buffer := buffer.modify j fun glyph => if glyph.place < IndicPlace.smvd.number then { glyph with place } else glyph
      done := i + 1
    else if isVowelSign (buffer.at_ i) then done := i + 1
  return buffer

/-- Merges the clusters of glyphs that have changed places from the base on. `old` says where each glyph was. -/
private def mergeMoved (buffer : Buffer) (start stop base : Nat) (old : Array Nat) : Buffer :=
  if style.isOld || stop - start > 127 then buffer.mergeClusters base stop
  else
    -- The places that glyphs have moved to from each other, in a circle.
    let rec circle (first i : Nat) : (steps : Nat) → List Nat
      | 0 => []
      | steps + 1 =>
        let next := start + old[i - start]!
        if next == first then [i] else i :: circle first next steps
    (stop - base).fold (init := buffer) fun i _ buffer =>
      let circle := circle (base + i) (base + i) old.size
      if circle.any fun other => base ≤ other && other < base + i then buffer
      else buffer.mergeClusters (max base (circle.foldl min stop)) (circle.foldl max base + 1)

/-- Picks the glyphs of a syllable for the features that change the forms of consonants. -/
private def pick (buffer : Buffer) (start stop base : Nat) : Buffer := Id.run do
  let { rules, isOld, rphf, pref, blwf, pstf, half, abvf, .. } := style
  let mut buffer := buffer.enable start (buffer.find start stop (!·.isAt .raToBecomeReph)) rphf.mask
  buffer := buffer.enable start base (if !isOld && rules.lowersFirst then half ||| blwf.mask else half)
  buffer := buffer.enable (base + 1) stop (blwf.mask ||| abvf ||| pstf.mask)
  if isOld && style.isScript ["Deva"] then
    -- The letter ra has its form below the others before the base, too, unless a joiner asks for another one.
    for i in [start:base - 1] do
      if (buffer.at_ i).isPart [.ra] && (buffer.at_ (i + 1)).isPart [.h]
          && (i + 2 == base || !(buffer.at_ (i + 2)).isPart [.zwj]) then
        buffer := buffer.enable i (i + 2) blwf.mask
  if pref.mask != 0 && base + 2 < stop then
    for i in [base + 1:stop - 1] do
      if pref.wouldChange #[(buffer.at_ i).id, (buffer.at_ (i + 1)).id] then
        buffer := buffer.enable i (i + 2) pref.mask
        break
  -- A non-joiner keeps the consonant before it from taking its half form.
  for i in [start + 1:stop] do
    if (buffer.at_ i).isStill [.zwnj] then
      for j in [(buffer.findLast? start i isConsonant).getD start:i] do
        buffer := buffer.modify j fun glyph => { glyph with mask := glyph.mask &&& ~~~half }
  return buffer

/-- Puts a syllable in the order that the font's lookups expect. -/
private def arrange (start stop : Nat) (buffer : Buffer) : Buffer :=
  let buffer :=
    -- In older texts in Kannada a joiner also comes after the virama that it's about.
    if style.isScript ["Knda"] && start + 3 ≤ stop && (buffer.at_ start).isStill [.ra] && isVirama (buffer.at_ (start + 1))
        && (buffer.at_ (start + 2)).isStill [.zwj] then
      (buffer.mergeClusters (start + 1) (start + 3)).move (start + 1) (start + 2)
    else buffer
  let (base, hasReph) := style.findBase buffer start stop
  let buffer := style.assignPlaces buffer start stop base hasReph
  let sorted := (buffer.glyphs.extract start stop).zipIdx.toList.mergeSort fun one other => one.1.place ≤ other.1.place
  -- Of several vowel signs on the left, the last one comes first.
  let (first, others) := sorted.span (·.1.place < IndicPlace.preM.number)
  let (left, others) := others.span (·.1.isAt .preM)
  let left := (left.splitBy fun _ (glyph, _) => !isVowelSign glyph).reverse.flatten
  let sorted := (first ++ left ++ others).toArray
  let buffer := buffer.overwrite start (sorted.map (·.1))
  let base := buffer.find start stop (·.isAt .baseC)
  style.pick (style.mergeMoved buffer start stop base (sorted.map (·.2))) start stop base

/-- Finds the base again, since some glyphs have become others. Also says whether a consonant after it can still move
before it. -/
private def findBaseAgain (buffer : Buffer) (start stop : Nat) : Buffer × Nat × Bool := Id.run do
  let { pref, .. } := style
  let mut buffer := buffer
  let mut base := buffer.find start stop (IndicPlace.baseC.number ≤ ·.place)
  let mut hasPref := pref.mask != 0
  if base < stop then
    let candidate := buffer.find (base + 1) stop (·.mask &&& pref.mask != 0)
    if candidate < stop && !(buffer.at_ candidate).isWholeLigature then
      -- The font has no such form for this consonant, which is the base then.
      base := buffer.find candidate stop (!isVirama ·)
      hasPref := false
      if base < stop then buffer := buffer.modify base (·.putAt .baseC)
  if base < stop then
    if style.isScript ["Mlym"] then
      -- Consonants that could have got a form below the base, but haven't, come before it.
      let mut next := base + 1
      for _ in [base:stop] do
        let virama := buffer.find next stop (!isJoiner ·)
        if virama == stop || !isVirama (buffer.at_ virama) then break
        next := buffer.find (virama + 1) stop (!isJoiner ·)
        if next < stop && isConsonant (buffer.at_ next) && (buffer.at_ next).isAt .belowC then
          base := next
          buffer := buffer.modify base (·.putAt .baseC)
        next := next + 1
    if start < base && IndicPlace.baseC.number < (buffer.at_ base).place then base := base - 1
  if base == stop && start < base && (buffer.at_ (base - 1)).isStill [.zwj] then base := base - 1
  if base < stop then base := (buffer.findLast? start (base + 1) (!·.isStill [.n, .h])).getD start
  return (buffer, base, hasPref)

/-- Moves the vowel signs on the left closer to the base, behind the last consonant that has kept its virama. -/
private def moveSigns (buffer : Buffer) (start stop base : Nat) : Buffer × Nat := Id.run do
  let mut buffer := buffer
  let mut base := base
  let rec search : Nat → Nat
    | 0 => start
    | i + 1 =>
      let glyph := buffer.at_ (i + 1)
      if i < start then start
      else if !glyph.isStill [.m, .mPst, .h] then search i
      else if !isVirama glyph || glyph.isAt .preM then start
      -- A joiner after the virama asks for a half form, which the signs stay before.
      else if i + 2 < stop && (buffer.at_ (i + 2)).isPart [.zwj] then search i
      else i + 1
  let last := if base == stop then base - 2 else base - 1
  let last := if style.isScript ["Mlym", "Taml"] then last else search last
  if start < last && !(buffer.at_ last).isAt .preM then
    let mut place := last
    for i in [0:last - start] do
      let old := last - 1 - i
      if (buffer.at_ old).isAt .preM then
        if old < base && base ≤ place then base := base - 1
        buffer := (buffer.move old place).mergeClusters place (min stop (base + 1))
        place := place - 1
  else
    let first := buffer.find start base (·.isAt .preM)
    if first < base then buffer := buffer.mergeClusters first (min stop (base + 1))
  return (buffer, base)

/-- Where the reph goes. That is behind the first consonant that has kept its virama, or else where the script has it. -/
private def rephPlace (buffer : Buffer) (start stop base : Nat) : Nat :=
  let { rephPlace, .. } := style.rules
  let virama := buffer.find (start + 1) base isVirama
  if virama < base then if virama + 1 < base && isJoiner (buffer.at_ (virama + 1)) then virama + 1 else virama
  else if rephPlace == .afterMain && base < stop then
    buffer.find (base + 1) stop (IndicPlace.afterMain.number < ·.place) - 1
  else if rephPlace == .afterSub && base < stop then
    buffer.find (base + 1) stop (fun glyph => glyph.isAt .postC || glyph.isAt .afterPost || glyph.isAt .smvd) - 1
  else
    let last := (buffer.findLast? start stop (!·.isAt .smvd)).getD start
    if !isVirama (buffer.at_ last) then last
    else
      -- It goes before a virama that follows a vowel sign.
      (last - (base + 1)).fold (init := last) fun i _ place =>
        if base + 1 + i < place && isVowelSign (buffer.at_ (base + 1 + i)) then place - 1 else place

/-- Puts a syllable in the order in which it's written, now that its consonants have their forms. -/
private def rearrange (start stop : Nat) (buffer : Buffer) : Buffer :=
  let { virama, pref, init, .. } := style
  -- A virama stays one even if it was part of a ligature that the font has taken apart again.
  let buffer := if virama == 0 then buffer else (stop - start).fold (init := buffer) fun i _ buffer =>
    buffer.modify (start + i) fun glyph =>
      if glyph.id == virama && glyph.hasProps GlyphProps.ligated && glyph.hasProps GlyphProps.multiplied then
        { glyph with
          part := IndicPart.h.number, props := glyph.props &&& ~~~(GlyphProps.ligated ||| GlyphProps.multiplied) }
      else glyph
  let (buffer, base, hasPref) := style.findBaseAgain buffer start stop
  let (buffer, base) := if start + 1 < stop && start < base then style.moveSigns buffer start stop base else (buffer, base)
  let first := buffer.at_ start
  let (buffer, base) :=
    -- The font has made one glyph of the reph, unless it's a character of its own.
    if start + 1 < stop && first.isAt .raToBecomeReph && first.isPart [.repha] != first.isWholeLigature then
      let place := style.rephPlace buffer start stop base
      ((buffer.mergeClusters start (place + 1)).move start place, if start < base && base ≤ place then base - 1 else base)
    else (buffer, base)
  let consonant := if hasPref then buffer.find (base + 1) stop (·.mask &&& pref.mask != 0) else stop
  let buffer :=
    if consonant < stop && (buffer.at_ consonant).isWholeLigature then
      let place := if style.isScript ["Mlym", "Taml"] then base
        else (buffer.findLast? start base (·.isStill [.m, .mPst, .h])).elim start (· + 1)
      let place := if start < place && isVirama (buffer.at_ (place - 1)) && isJoiner (buffer.at_ place) then place + 1 else place
      (buffer.mergeClusters place (consonant + 1)).move consonant place
    else buffer
  -- A vowel sign on the left can look different at the start of a word.
  let isInWord := start != 0 &&
    let { category, .. } := buffer.at_ (start - 1)
    Category.cf.ctorIdx ≤ category.ctorIdx && category.ctorIdx ≤ Category.mn.ctorIdx
  if (buffer.at_ start).isAt .preM && !isInWord then buffer.enable start (start + 1) init else buffer

end Style

private def stages : Array (Array Wish) :=
  let one (name : String) : Array Wish :=
    if ["rphf", "pref", "blwf", "abvf", "half", "pstf"].contains name then Wish.some [name] .strict else Wish.all [name] .strict
  #[#[], Wish.all ["locl", "ccmp"] .inSyllable]
    ++ #["nukt", "akhn", "rphf", "rkrf", "pref", "blwf", "abvf", "half", "pstf", "vatu", "cjct"].map one
    ++ #[Wish.some ["init"] .strict ++ Wish.all ["pres", "abvs", "blws", "psts", "haln"] .strict]

private def spelling : Spelling := { Spelling.ofSyllables with
  -- Some letters stay whole, although Unicode has parts for them.
  decompose := fun char => if [0x0931, 0x09DC, 0x09DD, 0x0B94].contains char then none else decompose? char
  compose := fun first second =>
    if first == 0x09AF && second == 0x09BC then some 0x09DF else Spelling.ofSyllables.compose first second }

def shaper : Shaper where
  stages := fun _ _ => stages
  overrides := #[{ tag := tag "liga", value := 0 }]
  markWidths := .kept
  hasFallback := false
  steps := fun setting =>
    let { face, script, .. } := setting
    let style := Style.ofSetting setting
    let grammar := grammar.get
    let arrange (buffer : Buffer) : Buffer :=
      let buffer := if style.virama == 0 then buffer else buffer.modifyAll fun glyph =>
        if glyph.isAt .baseC then glyph.putAt (style.placeOf glyph.id) else glyph
      (buffer.completeSyllables face IndicPart.dottedCircle.number (reph? := IndicPart.repha.number)
        (place := IndicPlace.end.number)).arrangeSyllables style.arrange
    { spelling
      prepare := (·.separateVowels script)
      pick := Buffer.findIndicParts
      afterStage := fun
        | 0 => (·.findSyllables grammar)
        | 1 => arrange
        | 12 => (·.forSyllables style.rearrange)
        | _ => id }

end Font.OpenType.Indic

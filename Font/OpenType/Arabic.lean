import Font.OpenType.Shaper

/-! Arabic, and other scripts whose letters take another form where they join their neighbours. -/

namespace Font.OpenType.Arabic

/-- The forms of a letter, by the features for them. The second and third ones are for Syriac's alaph. -/
inductive Form where
  | isol | fina | fin2 | fin3 | medi | med2 | init

namespace Form

private def tags : Array Tag := #["isol", "fina", "fin2", "fin3", "medi", "med2", "init"].map tag

end Form

/-- Whether a letter joins the next one, which is so in the states 2 and 3. In the first of them the letter doesn't join
the one before it. The other states tell letters apart that change the form of an alaph after them. -/
private abbrev State := Nat

/-- What a letter does to the form of the letter before it, its own form, and the state after it. -/
private def step (state : State) (joining : Joining) : Option Form × Option Form × State :=
  let isJoined := state == 2 || state == 3
  match joining with
  | .left => (none, some .isol, 2)
  | .right | .dual | .alaph | .dalath =>
    let before := match state with
      | 2 => some .init
      | 3 => some .medi
      | 4 => some .med2
      | 5 => some .isol
      | _ => none
    let own := if isJoined then .fina else match joining, state with
      | .alaph, 0 => .isol
      | .alaph, 6 => .fin3
      | .alaph, _ => .fin2
      | _, _ => .isol
    let next := match joining with
      | .dual => if isJoined then 3 else 2
      | .alaph => if isJoined then 4 else if state == 0 then 1 else 5
      | .dalath => 6
      | _ => 1
    (before, some own, next)
  | _ => (none, none, 0)

private def joiningOf (char : UInt32) : Joining :=
  let { joining, category, .. } := traits char
  match joining, category with
  | .unknown, .mn | .unknown, .me | .unknown, .cf => .transparent
  | .unknown, _ => .none
  | joining, _ => joining

/-- Picks for each letter the feature for its form. -/
def join (map : FeatureMap) (buffer : Buffer) : Buffer :=
  let first (chars : Array UInt32) : Option Joining := chars.findSome? fun char =>
    match joiningOf char with
    | .transparent => none
    | joining => some joining
  let state := (first buffer.before).elim 0 fun joining => (step 0 joining).2.2
  let change (forms : Array (Option Form)) (i : Option Nat) (form : Option Form) : Array (Option Form) :=
    match i, form with
    | some i, some form => forms.set! i form
    | _, _ => forms
  let (forms, last, state) := buffer.glyphs.foldl (init := (#[], none, state)) fun (forms, last, state) glyph =>
    match joiningOf glyph.char with
    | .transparent => (forms.push none, last, state)
    | joining =>
      let (before, own, next) := step state joining
      ((change forms last before).push own, some forms.size, next)
  let forms := (first buffer.after).elim forms fun joining => change forms last (step state joining).1
  -- Mongolian variation selectors go with the letter before them.
  let forms := buffer.glyphs.size.fold (init := forms) fun i _ forms =>
    let char := buffer.glyphs[i].char
    if i != 0 && (0x180B ≤ char && char ≤ 0x180D || char == 0x180F) then forms.set! i forms[i - 1]! else forms
  let masks := Form.tags.map map.bit
  { buffer with glyphs := buffer.glyphs.mapIdx fun i (glyph : Glyph) =>
    match forms[i]! with
    | some form => { glyph with mask := glyph.mask ||| masks[form.ctorIdx]! }
    | none => glyph }

/-- Marks that modify a letter, and so come before its vowel signs. -/
private def modifiers : Array UInt32 :=
  #[0x0654, 0x0655, 0x0658, 0x06DC, 0x06E3, 0x06E7, 0x06E8, 0x08CA, 0x08CB, 0x08CD, 0x08CE, 0x08CF, 0x08D3, 0x08F3]

/-- Moves the modifiers among the marks below a letter to the front, and then those among the marks above it, as
Unicode's technical report 53 says. -/
private def reorder (start stop : Nat) (buffer : Buffer) : Buffer := Id.run do
  let mut buffer := buffer
  let mut front := start
  let mut next := start
  -- The modifiers get classes that keep the marks sorted.
  for ((combining, new) : UInt8 × UInt8) in [(220, 25), (230, 26)] do
    let first := buffer.find next stop (·.combining ≥ combining)
    next := buffer.find first stop fun mark => mark.combining != combining || !modifiers.contains mark.char
    if first < next then buffer := buffer.mergeClusters front next
    for i in [first:next] do
      buffer := (buffer.modify i ({ · with combining := new })).move i front
      front := front + 1
  return buffer

/-- Rows of a letter and its forms in the order of `Form`, as Unicode has them as characters of their own. -/
private def letters : Thunk (Array (Array UInt32)) := .mk fun _ => Characters.rows (include_str "characters/forms.txt") 5

/-- Rows of two or three such forms and a ligature of them. The third one is 0 if there are only two. -/
private def ligatures : Thunk (Array (Array UInt32)) := .mk fun _ =>
  Characters.rows (include_str "characters/ligatures.txt") 4

/-- Writes a lookup of the table `GSUB` that replaces rows of glyphs by single ones. -/
private def lookupBytes (ignoresMarks : Bool) (rules : Array (List GlyphId × GlyphId)) : ByteArray :=
  let first (rule : List GlyphId × GlyphId) : GlyphId := rule.1.headD 0
  let sets := (rules.toList.mergeSort (first · ≤ first ·)).splitBy (first · == first ·)
  let ligature : List GlyphId × GlyphId → List Nat
    | (glyphs, whole) => [whole.toNat, glyphs.length] ++ glyphs.tail.map (·.toNat)
  -- Offsets to parts that follow each other after the first `start` words.
  let offsets (start : Nat) (parts : List (List Nat)) : List Nat :=
    (parts.foldl (init := (start, [])) fun (start, offsets) part => (start + part.length, offsets ++ [2 * start])).2
  let withOffsets (head : List Nat) (parts : List (List Nat)) : List Nat :=
    head ++ offsets (head.length + parts.length) parts ++ parts.flatten
  let setWords := sets.map fun set => withOffsets [set.length] (set.map ligature)
  let coverage := [1, sets.length] ++ sets.map fun set => (first (set.headD ([], 0))).toNat
  let start := 3 + sets.length
  let subtable := [1, 2 * start, sets.length] ++ offsets (start + coverage.length) setWords ++ coverage ++ setWords.flatten
  ([4, if ignoresMarks then 8 else 0, 1, 8] ++ subtable).foldl (init := .empty) fun bytes (word : Nat) =>
    (bytes.push (word / 256).toUInt8).push word.toUInt8

/-- For fonts that don't have the features of Arabic, puts letters into the forms that Unicode has as characters of their
own. -/
private def shapeByCharacters (face : Face) (map : FeatureMap) : Buffer → Buffer :=
  let isNeeded := [Form.isol, .fina, .medi, .init].all fun form => map.isMissing Form.tags[form.ctorIdx]!
  let glyphs? (chars : List UInt32) : Option (List GlyphId) :=
    if chars.all face.has then some (chars.map face.glyph) else none
  let ofForm (column : Nat) : Array (List GlyphId × GlyphId) := letters.get.filterMap fun row => do
    let [letter, form] ← glyphs? [row[0]!, row[column]!] | none
    guard (letter != form)
    return ([letter], form)
  let isMark (row : Array UInt32) : Bool := row[0]! == 0x0651
  let hasThree (row : Array UInt32) : Bool := row[2]! != 0
  let ofLigatures (isWanted : Array UInt32 → Bool) : Array (List GlyphId × GlyphId) :=
    (ligatures.get.filter isWanted).filterMap fun row => do
      let whole :: parts ← glyphs? (row[3]! :: row[0]! :: row[1]! :: if hasThree row then [row[2]!] else []) | none
      return (parts, whole)
  let lookups : Thunk (Array (Tag × ByteArray)) := .mk fun _ =>
    #[(tag "init", true, ofForm 4), (tag "medi", true, ofForm 3), (tag "fina", true, ofForm 2), (tag "isol", true, ofForm 1),
      (tag "rlig", true, ofLigatures hasThree), (tag "rlig", true, ofLigatures fun row => !isMark row && !hasThree row),
      (tag "rlig", false, ofLigatures isMark)].map
      fun (tag, ignoresMarks, rules) => (tag, lookupBytes ignoresMarks rules)
  fun buffer =>
    if !isNeeded then buffer
    else lookups.get.foldl (init := buffer.updateDigest) fun buffer (tag, data) =>
      let context : Context := {
        definitions := face.definitions, isPositioning := false, mask := map.bit tag, passesJoiners := true, passesNonJoiners := true
        staysInSyllable := false, isRandom := false
        table := { data, isPresent := true, scripts := 0, features := 0, lookups := #[], replaced := #[] } }
      context.apply (.read data false 0 0) buffer

/-- The parts of a sign that is stretched over a word. The font makes them of its character: every second one, but not
the first, can be repeated. -/
private inductive Tile where
  | none | fixed | repeated
deriving BEq

private def Tile.of (glyph : Glyph) : Tile := #[Tile.none, .fixed, .repeated].getD glyph.part.toNat .none

/-- Marks the parts of signs that have just been made. -/
private def markTiles (buffer : Buffer) : Buffer :=
  buffer.modifyAll fun glyph =>
    if !glyph.hasProps GlyphProps.multiplied then glyph
    else { glyph with part := if glyph.ligaturePart % 2 == 0 then 1 else 2 }

/-- Stretches signs over the letters after them, such as the line that marks an abbreviation in Syriac. -/
private def stretch (face : Face) (buffer : Buffer) : Buffer :=
  if !buffer.glyphs.any (Tile.of · != .none) then buffer
  else
    let isBackward := buffer.direction.isBackward
    let turn {α} (things : List α) : List α := if isBackward then things.reverse else things
    let all := (turn (go isBackward (turn (buffer.glyphs.zip buffer.positions).toList))).toArray
    { buffer with glyphs := all.map (·.1), positions := all.map (·.2) }
where
  isInWord (glyph : Glyph) : Bool :=
    glyph.isIgnorable || match glyph.category with
      | .cn | .co | .lm | .lo | .mc | .me | .mn | .nd | .nl | .no | .sc | .sk | .sm | .so => true
      | _ => false
  go (isBackward : Bool) : List (Glyph × Position) → List (Glyph × Position)
    | [] => []
    | first :: rest =>
      if Tile.of first.1 == .none then first :: go isBackward rest
      else
        let tiles := first :: rest.takeWhile (Tile.of ·.1 != .none)
        have := (List.dropWhile_sublist (l := rest) (Tile.of ·.1 != .none)).length_le
        let rest := rest.dropWhile (Tile.of ·.1 != .none)
        let word := rest.takeWhile fun (glyph, _) => Tile.of glyph == .none && isInWord glyph
        lay isBackward tiles (word.foldl (· + ·.2.xAdvance) 0) ++ go isBackward rest
  termination_by glyphs => glyphs.length
  decreasing_by all_goals simp_all; try omega
  /-- Puts the parts next to each other until they are as wide as the word. -/
  lay (isBackward : Bool) (tiles : List (Glyph × Position)) (width : Int32) : List (Glyph × Position) :=
    let widthOf (glyph : Glyph) : Int32 := face.advance glyph.id
    let (repeated, fixed) := tiles.partition (Tile.of ·.1 == .repeated)
    let sum (tiles : List (Glyph × Position)) : Int32 := tiles.foldl (· + widthOf ·.1) 0
    let step := sum repeated
    let left := width - sum fixed
    let copies := if step < left && 0 < step then left / step - 1 else 0
    -- One more copy fills the rest, and all of them overlap a bit.
    let isShort := step * (copies + 1) < left && !repeated.isEmpty
    let copies := if isShort then copies + 1 else copies
    let excess := (copies + 1) * step - left
    let (overlap, left) := if isShort && 0 < excess then (excess / (copies * repeated.length.toInt32), 0) else (0, left)
    let copies := if buffer.limit < copies.toNatClampNeg * repeated.length then 0 else copies.toNatClampNeg
    (tiles.foldl (init := (#[], left / 2)) fun (laid, x) (glyph, place) =>
      (if Tile.of glyph == .repeated then copies + 1 else 1).fold (init := (laid, x)) fun i _ (laid, x) =>
        let next := (if isBackward then x - widthOf glyph else x + widthOf glyph)
        let next := if i == 0 then next else if isBackward then next + overlap else next - overlap
        (laid.push (glyph, { place with xAdvance := 0, xOffset := if isBackward then next else x }), next)).1.toList

/-- The features come one after another, as Microsoft's specification for Arabic says. A joiner keeps letters from
becoming a ligature here. -/
private def stages (script : Tag) (has : Tag → Bool) : Array (Array Wish) :=
  let strict (wishes : Array Wish) : Array Wish := wishes.map ({ · with passesJoiners := false })
  let isArabic := script == tag "Arab"
  let forms := Form.tags.map fun (tag : Tag) =>
    strict #[{ tag, isGlobal := false, hasFallback := isArabic && tag.toUInt8 != 0x32 && tag.toUInt8 != 0x33 }]
  let ligatures := strict #[{ tag := tag "rlig", hasFallback := true }]
  let alternates := strict (Wish.all ["calt"])
  let first := #[Wish.all ["stch"], strict (Wish.all ["ccmp", "locl"])] ++ forms
  let ligatures := if isArabic then #[ligatures, alternates] else #[ligatures ++ alternates]
  let last := strict (Wish.all ["liga", "clig", "mset"])
  if has (tag "rclt") then first ++ ligatures.modify (ligatures.size - 1) (· ++ last) else first ++ ligatures.push last

def shaper : Shaper where
  stages
  steps := fun { face, script, map, .. } =>
    let shapeByCharacters := shapeByCharacters face map
    { pick := join map, spelling := { reorder }
      afterStage := fun
        | 0 => if map.bit (tag "stch") == 0 then id else markTiles
        -- This stage has the ligatures.
        | 9 => if script == tag "Arab" then shapeByCharacters else id
        | _ => id
      finish := stretch face }

end Font.OpenType.Arabic

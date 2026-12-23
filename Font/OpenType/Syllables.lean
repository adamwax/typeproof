import Font.OpenType.Pattern
import Font.OpenType.Shaper

/-! What the shapers share that put the letters of a syllable in another order. -/

namespace Font.OpenType

@[inline] def IndicPart.number (part : IndicPart) : UInt8 := part.ctorIdx.toUInt8
@[inline] def IndicPlace.number (place : IndicPlace) : UInt8 := place.ctorIdx.toUInt8
@[inline] def UniversalPart.number (part : UniversalPart) : UInt8 := part.ctorIdx.toUInt8

instance : Coe IndicPart Pattern := ⟨fun part => .one [part.number]⟩
instance : Coe UniversalPart Pattern := ⟨fun part => .one [part.number]⟩

/-- The syllables of a script, by what they look like. If several patterns fit, the longest syllable counts, and then
the first pattern. -/
structure Grammar where
  patterns : Array (Matching × SyllableKind)

namespace Grammar

def ofPatterns (patterns : List (Pattern × SyllableKind)) : Grammar where
  patterns := (patterns.map fun (pattern, kind) => (pattern.matching, kind)).toArray

/-- The syllable that starts with a part, and its end. A part that starts none stands alone. -/
private def next (grammar : Grammar) (parts : Array UInt8) (start : Nat) : SyllableKind × Nat :=
  let (kind, stop) := grammar.patterns.foldl (init := (.none, start)) fun (kind, stop) (pattern, other) =>
    let longest := pattern.longest parts start
    if stop < longest then (other, longest) else (kind, stop)
  (kind, max stop (start + 1))

end Grammar

/-- For lookups that don't look beyond a syllable. -/
def Wish.inSyllable : Wish := { tag := 0, staysInSyllable := true }

/-- For lookups that joiners also stop. -/
def Wish.strict : Wish := { inSyllable with passesJoiners := false, passesNonJoiners := false }

namespace Glyph

/-- Whether the glyph's character is one of these parts of a syllable. -/
def isPart (glyph : Glyph) (parts : List IndicPart) : Bool :=
  parts.any (·.number == glyph.part)

/-- The same, unless the glyph has become a ligature. -/
def isStill (glyph : Glyph) (parts : List IndicPart) : Bool :=
  !glyph.hasProps GlyphProps.ligated && glyph.isPart parts

@[inline] def isAt (glyph : Glyph) (place : IndicPlace) : Bool := glyph.place == place.number

@[inline] def putAt (glyph : Glyph) (place : IndicPlace) : Glyph := { glyph with place := place.number }

/-- Whether the glyph is a ligature, and not a part of several that it was replaced by. -/
def isWholeLigature (glyph : Glyph) : Bool :=
  glyph.hasProps GlyphProps.ligated && !glyph.hasProps GlyphProps.multiplied

/-- The dotted circle that stands for a letter which is missing before a sign. -/
def circleBefore (sign : Glyph) : Glyph :=
  { sign with char := 0x25CC, flags := sign.flags &&& ~~~CharFlag.continuation }

end Glyph

namespace Buffer

variable (buffer : Buffer)

/-- Finds the syllables. Glyphs that are skipped don't count as parts of them, but go with the syllable before. -/
def findSyllables (grammar : Grammar) (isSkipped : Nat → Bool := fun _ => false) : Buffer :=
  let seen := (Array.range buffer.glyphs.size).filter (!isSkipped ·)
  go seen (seen.map fun i => (buffer.at_ i).part) 0 1 buffer
where
  go (seen : Array Nat) (parts : Array UInt8) (i : Nat) (syllable : UInt8) (buffer : Buffer) : Buffer :=
    if i < parts.size then
      let (kind, stop) := grammar.next parts i
      let position (i : Nat) : Nat := seen.getD i buffer.glyphs.size
      let start := position i
      let buffer := (position stop - start).fold (init := buffer) fun i _ buffer =>
        buffer.modify (start + i) ({ · with syllable, kind })
      go seen parts (max stop (i + 1)) (if syllable == 0xFF then 1 else syllable + 1) buffer
    else buffer
  termination_by parts.size - i

@[inline] def forSyllables (change : Nat → Nat → Buffer → Buffer) : Buffer :=
  buffer.forGroups (fun one other => one.syllable == other.syllable) change

/-- Changes the syllables whose letters are put in order. -/
@[inline] def arrangeSyllables (change : Nat → Nat → Buffer → Buffer) : Buffer :=
  buffer.forSyllables fun start stop buffer =>
    match (buffer.at_ start).kind with
    | .whole | .broken => change start stop buffer
    | _ => buffer

/-- Turns the order of the vowel signs on the left around, as each of them is written before those that are already
there. What belongs to a sign stays behind it. -/
def turnSigns (start stop : Nat) (isSign : Glyph → Bool) : Buffer :=
  let first := buffer.find start stop (·.isAt .preM)
  let signs := buffer.glyphs.extract first (buffer.find first stop (!·.isAt .preM))
  buffer.overwrite first (signs.toList.splitBy fun _ glyph => !isSign glyph).reverse.flatten.toArray

/-- Looks up what the characters are in their syllables. -/
def findIndicParts : Buffer :=
  buffer.modifyAll fun glyph =>
    let { indicPart, indicPlace, .. } := traits glyph.char
    { glyph with part := indicPart.number, place := indicPlace.number }

/-- Puts a dotted circle into each broken syllable, if the font has one. It goes after a reph, and becomes a part of the
syllable like others. -/
def completeSyllables (face : Face) (part : UInt8) (reph? : Option UInt8 := none) (place : UInt8 := 0) : Buffer :=
  let id := face.glyph 0x25CC
  if id == 0 || !buffer.glyphs.any (·.kind == .broken) then buffer
  else
    let complete (syllable : List Glyph) : List Glyph :=
      match syllable with
      | [] => []
      | { kind, cluster, mask, syllable := number, .. } :: _ =>
        if kind != .broken then syllable
        else
          let (rephs, others) := syllable.span fun glyph => some glyph.part == reph?
          rephs ++ { char := 0x25CC, id, cluster, mask, syllable := number, kind, part, place, category := .cc } :: others
    let syllables := buffer.glyphs.toList.splitBy fun one other => one.syllable == other.syllable
    { buffer with glyphs := (syllables.flatMap complete).toArray }

end Buffer

/-- Takes vowel signs of several parts apart, so that each part can go to its side of the base, and leaves them so. -/
def Spelling.ofSyllables : Spelling where
  splitting := .always
  compose := fun first second => if (traits first).category.isMark then none else compose? first second

/-- Vowels with the signs that would make them look like other vowels. -/
private def lookalikes : Thunk (Std.HashSet (UInt32 × UInt32)) := .mk fun _ =>
  .ofArray ((Characters.rows (include_str "characters/vowels.txt") 2).map fun row => (row[0]!, row[1]!))

/-- Puts a dotted circle between a vowel and a sign if they would look like another vowel together. -/
def Buffer.separateVowels (script : Tag) (buffer : Buffer) : Buffer :=
  let areAlike (vowel sign : Glyph) : Bool :=
    lookalikes.get.contains (vowel.char, sign.char) && (traits vowel.char).script == script
  let isDevanagari := script == tag "Deva"
  let rec separate : List Glyph → List Glyph
    | first :: second :: rest =>
      if areAlike first second then first :: second.circleBefore :: second :: separate rest
      else match rest with
        | third :: others =>
          -- A reph on the letter i looks like the letter ii.
          if isDevanagari && first.char == 0x0930 && second.char == 0x094D && third.char == 0x0907 then
            first :: second :: third.circleBefore :: third :: separate others
          else first :: separate (second :: third :: others)
        | [] => [first, second]
    | glyphs => glyphs
  { buffer with glyphs := (separate buffer.glyphs.toList).toArray }

end Font.OpenType

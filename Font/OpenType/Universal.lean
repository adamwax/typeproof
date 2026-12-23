import Font.OpenType.Arabic
import Font.OpenType.Syllables

/-!
All other scripts whose letters form syllables, from Balinese to Tibetan and hieroglyphs. They share the model of
Microsoft's Universal Shaping Engine: a base with others below it, then vowel signs and marks, each on its side.
-/

namespace Font.OpenType.Universal

open UniversalPart Pattern in
private def grammar : Thunk Grammar := .mk fun _ =>
  let virama : Pattern := h ||| hvm ||| is ||| sk
  let consonantMarks : Pattern := many cmAbv ++ many cmBlw
  let consonants : Pattern := consonantMarks ++ many ((virama ++ b ||| sub) ++ consonantMarks)
  let medials : Pattern := maybe mPre ++ maybe mAbv ++ maybe mBlw ++ maybe mPst
  let vowels : Pattern := many vPre ++ many vAbv ++ many vBlw ++ many vPst ||| h
  let vowelMarks : Pattern := maybe hvm ++ many vmPre ++ many vmAbv ++ many vmBlw ++ many vmPst
  let finals : Pattern := many fAbv ++ many fBlw ++ many fPst ++ (many fmAbv ++ many fmBlw ||| maybe fmPst)
  let tail : Pattern := consonants ++ medials ++ vowels ++ vowelMarks ++ many (sk ++ b) ++ (finals ||| sk)
    ||| consonants ++ (is ||| rk)
  let symbolMarks : Pattern := smAbv ++ many smAbv ++ many smBlw ||| smBlw ++ many smBlw
  let hieroglyph : Pattern := g ++ maybe hr ++ maybe hm ++ many se
  let rule (pattern : Pattern) (kind : SyllableKind) : Pattern × SyllableKind := (pattern ++ maybe zwnj, kind)
  .ofPatterns [
    rule (maybe (r ||| cs) ++ (b ||| gb) ++ tail) .whole,
    rule (n ++ many (hn ++ n) ++ maybe hn) .fixed,
    rule ((o ||| gb ||| sb) ++ maybe (tail ||| symbolMarks)) .whole,
    rule (many sb ++ hieroglyph ++ many (j ++ many sb ++ maybe hieroglyph)) .none,
    (fmPst, .none),
    rule (maybe r ++ (tail ||| symbolMarks ||| hn ++ many (n ++ hn) ++ maybe n)) .broken]

/-- The features for the forms of syllables that are joined to their neighbours. -/
private def forms : List String := ["isol", "init", "medi", "fina"]

private def stages : Array (Array Wish) :=
  let inSyllable : Wish := { Wish.inSyllable with passesJoiners := false }
  let wish : Wish := { tag := 0, passesJoiners := false }
  #[#[], Wish.all ["locl", "ccmp", "nukt"] .inSyllable ++ Wish.all ["akhn"] inSyllable,
    Wish.some ["rphf"] inSyllable, Wish.all ["pref"] inSyllable,
    Wish.all ["rkrf", "abvf", "blwf", "half", "pstf", "vatu", "cjct"] inSyllable,
    Wish.some forms, Wish.all ["abvs", "blws", "haln", "pres", "psts"] wish]

private def isPart (glyph : Glyph) (parts : List UniversalPart) : Bool := parts.any (·.number == glyph.part)

private def isVirama (glyph : Glyph) : Bool :=
  isPart glyph [.h, .hvm, .is] && !glyph.hasProps GlyphProps.ligated

/-- Finds the syllables. A joiner of graphemes isn't part of one, and neither is a non-joiner that a mark follows. -/
private def findSyllables (buffer : Buffer) : Buffer :=
  buffer.findSyllables grammar.get fun i =>
    let glyph := buffer.at_ i
    isPart glyph [.cgj] || isPart glyph [.zwnj] &&
      buffer.glyphs[buffer.find (i + 1) buffer.glyphs.size (!isPart · [.cgj])]?.any (·.isUnicodeMark)

/-- Picks the glyphs at the start of each syllable that can become a reph. -/
private def pickRephs (mask : UInt32) (buffer : Buffer) : Buffer :=
  buffer.forSyllables fun start stop buffer =>
    buffer.enable start (if isPart (buffer.at_ start) [.r] then start + 1 else min stop (start + 3)) mask

/-- Picks the forms of whole syllables, by whether there are others next to them. -/
private def pickForms (map : FeatureMap) (buffer : Buffer) : Buffer :=
  let masks := forms.map fun name =>
    let mask := map.bit (tag name)
    if mask == FeatureMap.globalBit then 0 else mask
  let all := masks.foldl (· ||| ·) 0
  let isJoined (i : Nat) : Bool := buffer.glyphs[i]?.any (·.kind != .none)
  if all == 0 then buffer
  else buffer.forSyllables fun start stop buffer =>
    if !isJoined start then buffer
    else
      let form := match start != 0 && isJoined (start - 1), isJoined stop with
        | false, false => 0
        | false, true => 1
        | true, true => 2
        | true, false => 3
      (stop - start).fold (init := buffer) fun i _ buffer => buffer.modify (start + i) fun glyph =>
        { glyph with mask := glyph.mask &&& ~~~all ||| masks[form]! }

private def forgetSubstitutions (buffer : Buffer) : Buffer :=
  buffer.modifyAll fun glyph => { glyph with props := glyph.props &&& ~~~GlyphProps.substituted }

/-- Remembers what a feature has made of a syllable. That's the first glyph which has been replaced, if `holds` for all
glyphs before it and itself. -/
private def nameReplaced (part : UniversalPart) (holds : Glyph → Bool) (buffer : Buffer) : Buffer :=
  buffer.forSyllables fun start stop buffer =>
    let i := buffer.find start stop fun glyph => !holds glyph || glyph.hasProps GlyphProps.substituted
    if i < stop && holds (buffer.at_ i) then buffer.modify i ({ · with part := part.number }) else buffer

/-- Moves a reph behind the base, and vowel signs on the left before it. -/
private def arrange (start stop : Nat) (buffer : Buffer) : Buffer := Id.run do
  let mut buffer := buffer
  if isPart (buffer.at_ start) [.r] && start + 1 < stop then
    let place := buffer.find (start + 1) stop (fun glyph => isVirama glyph || isPart glyph afterBase) - 1
    buffer := (buffer.mergeClusters start (place + 1)).move start place
  let mut first := start
  for i in [start:stop] do
    let glyph := buffer.at_ i
    if isVirama glyph then first := i + 1
    -- Of several glyphs that have replaced one, only the first moves.
    else if isPart glyph [.vPre, .vmPre] && glyph.ligaturePart == 0 && first < i then
      buffer := (buffer.mergeClusters first (i + 1)).move i first
  return buffer
where
  afterBase : List UniversalPart :=
    [.fAbv, .fBlw, .fPst, .fmAbv, .fmBlw, .fmPst, .mAbv, .mBlw, .mPst, .mPre, .vAbv, .vBlw, .vPst, .vPre, .vmAbv, .vmBlw,
      .vmPst, .vmPre]

/-- The scripts whose letters join as in Arabic. -/
private def joinedScripts : Array Tag :=
  (Pdf.words "Adlm Arab Chrs Mand Mani Mong Nkoo Ougr Phag Phlp Rohg Sogd Syrc").map tag

def shaper : Shaper where
  stages := fun _ _ => stages
  markWidths := .droppedFirst
  hasFallback := false
  steps := fun { face, script, map, .. } =>
    let rphf := map.bit (tag "rphf")
    let areLettersJoined := joinedScripts.contains script
    { spelling := .ofSyllables
      prepare := (·.separateVowels script)
      pick := fun buffer =>
        let buffer := if areLettersJoined then Arabic.join map buffer else buffer
        buffer.modifyAll fun glyph => { glyph with part := (traits glyph.char).universalPart.number }
      afterStage := fun
        | 0 => fun buffer =>
          let buffer := pickRephs rphf (findSyllables buffer)
          if areLettersJoined then buffer else pickForms map buffer
        | 1 => forgetSubstitutions
        | 2 => fun buffer => forgetSubstitutions (nameReplaced .r (·.mask &&& rphf != 0) buffer)
        | 3 => nameReplaced .vPre fun _ => true
        | 4 => fun buffer =>
          (buffer.completeSyllables face UniversalPart.b.number (reph? := UniversalPart.r.number)).arrangeSyllables arrange
        | _ => id }

end Font.OpenType.Universal

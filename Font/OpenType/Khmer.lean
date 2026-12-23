import Font.OpenType.Syllables

/-! Khmer, where a consonant can have others below it. Each of them comes after the sign coeng. -/

namespace Font.OpenType.Khmer

open IndicPart Pattern in
private def grammar : Thunk Grammar := .mk fun _ =>
  let coeng := h
  let joiner : Pattern := zwj ||| zwnj
  let letter : Pattern := c ||| ra ||| v
  let consonant : Pattern := letter ++ maybe (maybe joiner ++ robatic)
  let marks : Pattern := many (many joiner ++ xGroup)
  let vowelSigns : Pattern :=
    maybe vPre ++ marks ++ maybe vBlw ++ marks ++ maybe (maybe joiner ++ vAbv) ++ marks ++ maybe vPst
  let tail : Pattern := marks ++ vowelSigns ++ marks ++ maybe (coeng ++ letter) ++ many yGroup
  let rest : Pattern := maybe robatic ++ many (coeng ++ consonant) ++ (coeng ||| tail)
  .ofPatterns [((consonant ||| placeholder ||| dottedCircle) ++ rest, .whole), (rest, .broken)]

private def stages : Array (Array Wish) :=
  let wish : Wish := { tag := 0, passesJoiners := false, passesNonJoiners := false }
  #[#[], Wish.all ["locl", "ccmp"] .inSyllable ++ Wish.some ["pref", "blwf", "abvf", "pstf", "cfar"] .strict,
    Wish.all ["pres", "abvs", "blws", "psts"] wish]

/-- Moves the letter ro below others, and vowel signs on the left, before the consonant. Picks the glyphs for the
features that change their forms. -/
private def arrange (map : FeatureMap) (start stop : Nat) (buffer : Buffer) : Buffer := Id.run do
  let pref := map.bit (tag "pref")
  let cfar := map.bit (tag "cfar")
  let mut buffer := buffer.enable (start + 1) stop (map.bit (tag "blwf") ||| map.bit (tag "abvf") ||| map.bit (tag "pstf"))
  let mut coengs := 0
  for i in [start + 1:stop] do
    let glyph := buffer.at_ i
    if glyph.isPart [.h] && coengs ≤ 2 && i + 1 < stop then
      coengs := coengs + 1
      if (buffer.at_ (i + 1)).isPart [.ra] then
        buffer := (buffer.enable i (i + 2) pref).mergeClusters start (i + 2)
        -- What follows can look different then.
        buffer := ((buffer.move i start).move (i + 1) (start + 1)).enable (i + 2) stop cfar
        coengs := 2
    else if glyph.isPart [.vPre] then buffer := (buffer.mergeClusters start (i + 1)).move i start
  return buffer

/-- Vowel signs with a part on the left. The font has the other part under the character for the whole. -/
private def decompose (char : UInt32) : Option (UInt32 × UInt32) :=
  if [0x17BE, 0x17BF, 0x17C0, 0x17C4, 0x17C5].contains char then some (0x17C1, char) else decompose? char

def shaper : Shaper where
  stages := fun _ _ => stages
  overrides := #[{ tag := tag "clig" }, { tag := tag "liga", value := 0 }]
  markWidths := .kept
  hasFallback := false
  steps := fun { face, map, .. } =>
    let grammar := grammar.get
    { spelling := { Spelling.ofSyllables with decompose }
      pick := Buffer.findIndicParts
      afterStage := fun
        | 0 => fun buffer =>
          ((buffer.findSyllables grammar).completeSyllables face IndicPart.dottedCircle.number).arrangeSyllables (arrange map)
        | _ => id }

end Font.OpenType.Khmer

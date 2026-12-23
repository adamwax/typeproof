import Font.OpenType.Syllables

/-! The script of Myanmar, for Burmese, Mon, Karen, Shan and others. -/

namespace Font.OpenType.Myanmar

open IndicPart Pattern in
private def grammar : Thunk Grammar := .mk fun _ =>
  let joiner : Pattern := zwj ||| zwnj
  let modifier : Pattern := sm ||| smPst
  let letter : Pattern := c ||| ra ||| v
  let kinzi : Pattern := ra ++ asat ++ h
  -- The sign n is the dot below.
  let dot : Pattern := maybe (n ++ maybe asat)
  let medials : Pattern := maybe my ++ maybe asat ++ maybe mr
    ++ maybe ((mw ++ maybe mh ++ maybe ml ||| mh ++ maybe ml ||| ml) ++ maybe asat)
  let vowels : Pattern := many (vPre ++ maybe vs) ++ many vAbv ++ many vBlw ++ many a ++ dot
  let vowelsAfter : Pattern := vPst ++ maybe mh ++ maybe ml ++ many asat ++ many vAbv ++ many a ++ dot
  let tones : Pattern := modifier ||| pt ++ many a ++ maybe n ++ maybe asat
  let tail : Pattern := many asat ++ medials ++ vowels ++ many vowelsAfter ++ many tones ++ maybe joiner
  let rest : Pattern := many (h ++ letter ++ maybe vs) ++ (h ||| tail)
  .ofPatterns [
    (maybe (kinzi ||| cs) ++ (letter ||| placeholder ||| dottedCircle) ++ maybe vs ++ rest, .whole),
    (joiner ||| smPst, .none),
    (maybe kinzi ++ maybe vs ++ rest, .broken)]

private def stages : Array (Array Wish) :=
  let inSyllable : Wish := { Wish.inSyllable with passesJoiners := false }
  let wish : Wish := { tag := 0, passesJoiners := false }
  #[#[], Wish.all ["locl", "ccmp"] .inSyllable] ++ #["rphf", "pref", "blwf", "pstf"].map (Wish.all [·] inSyllable)
    ++ #[Wish.all ["pres", "abvs", "blws", "psts"] wish]

/-- Puts a syllable in the order in which it's written. -/
private def arrange (start stop : Nat) (buffer : Buffer) : Buffer := Id.run do
  let isAt (i : Nat) (part : IndicPart) : Bool := (buffer.at_ i).isPart [part]
  -- A kinzi is a small letter above the base.
  let hasKinzi := start + 3 ≤ stop && isAt start .ra && isAt (start + 1) .asat && isAt (start + 2) .h
  let first := if hasKinzi then start + 3 else start
  let base := buffer.find first stop (·.isStill [.c, .cs, .ra, .v, .placeholder, .dottedCircle])
  let base := if base < stop then base else first
  let mut buffer := buffer
  let mut last := IndicPlace.afterMain
  for i in [start:stop] do
    let glyph := buffer.at_ i
    let place ←
      if i < first then pure IndicPlace.afterMain.number
      else if i < base then pure IndicPlace.preC.number
      else if i == base then pure IndicPlace.baseC.number
      else if glyph.isPart [.mr] then pure IndicPlace.preC.number
      else if glyph.isPart [.vPre] then pure IndicPlace.preM.number
      else if glyph.isPart [.vs] then pure (buffer.at_ (i - 1)).place
      else if last == .belowC && glyph.isPart [.a] then pure IndicPlace.beforeSub.number
      else
        if last == .afterMain && glyph.isPart [.vBlw] then last := .belowC
        else if last == .belowC && !glyph.isPart [.vBlw] then last := .afterSub
        pure last.number
    buffer := buffer.modify i ({ · with place })
  return (buffer.sortBy (·.place) start stop).turnSigns start stop (·.isPart [.vPre])

def shaper : Shaper where
  stages := fun _ _ => stages
  markWidths := .droppedFirst
  hasFallback := false
  steps := fun { face, .. } =>
    let grammar := grammar.get
    { spelling := { splitting := .always }
      pick := Buffer.findIndicParts
      afterStage := fun
        | 0 => (·.findSyllables grammar)
        | 1 => fun buffer => (buffer.completeSyllables face IndicPart.dottedCircle.number).arrangeSyllables arrange
        | _ => id }

end Font.OpenType.Myanmar

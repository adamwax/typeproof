import Font.OpenType.Shaper

/-! Thai and Lao, whose vowel sign am stands for two signs. -/

namespace Font.OpenType.Thai

/-- Whether a sign stands above the letter. Lao's characters are those of Thai with another bit set. -/
private def isAbove (char : UInt32) : Bool :=
  let char := char &&& ~~~0x80
  0x0E34 ≤ char && char ≤ 0x0E37 || 0x0E47 ≤ char && char ≤ 0x0E4E || char == 0x0E31 || char == 0x0E3B

/-- Takes the sign am apart, into a ring and the vowel sign aa. The ring goes below the other signs above the letter. -/
private def splitAm (buffer : Buffer) : Buffer :=
  if !buffer.glyphs.any (isAm ·.char) then buffer
  else (go buffer buffer.glyphs.size).restart
where
  isAm (char : UInt32) : Bool := char &&& ~~~0x80 == 0x0E33
  go (buffer : Buffer) : (steps : Nat) → Buffer
    | 0 => buffer
    | steps + 1 =>
      let glyph := buffer.current
      if !isAm glyph.char then go buffer.advance steps
      else
        let ring := { glyph with
          char := glyph.char - 0x0E33 + 0x0E4D, category := .mn, flags := glyph.flags ||| CharFlag.continuation }
        let buffer := (buffer.modify buffer.next ({ · with char := glyph.char - 1 })).push ring |>.advance
        let ringAt := buffer.done - 2
        let start := place buffer ringAt
        let buffer := buffer.mergeDone (if start == ringAt then start - 1 else start) buffer.done
        let ring := buffer.at_ ringAt
        let glyphs := (ringAt - start).fold (init := buffer.glyphs) fun i _ glyphs => glyphs.set! (ringAt - i) glyphs[ringAt - i - 1]!
        go { buffer with glyphs := glyphs.set! start ring } steps
  place (buffer : Buffer) : Nat → Nat
    | 0 => 0
    | i + 1 => if isAbove (buffer.at_ i).char then place buffer i else i + 1

def shaper : Shaper where
  hasFallback := false
  steps := fun _ => { prepare := splitAm }

end Font.OpenType.Thai

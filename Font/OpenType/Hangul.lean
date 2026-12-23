import Font.OpenType.Shaper

/-!
Korean, whose syllables are written as one character or letter by letter. A font either has a glyph for the whole
syllable or puts it together from its letters.
-/

namespace Font.OpenType.Hangul

/-! The letters that start a syllable, its vowels, and those that end it. -/

private def isLeading (char : UInt32) : Bool := char - 0x1100 < 0x60 || char - 0xA960 < 0x1D
private def isVowel (char : UInt32) : Bool := char - 0x1160 < 0x48 || char - 0xD7B0 < 0x17
private def isTrailing (char : UInt32) : Bool := char - 0x11A8 < 0x58 || char - 0xD7CB < 0x31

/-- Whether a letter also occurs as the last one of a syllable that is a character of its own. -/
private def isComposed (char : UInt32) : Bool := char - 0x11A8 < 27

private def isSyllable (char : UInt32) : Bool := char - 0xAC00 < 11172

/-- Replaces the next `count` characters by others, which form one syllable. The letters get the features for their
places in it, if there are several. -/
private def spell (buffer : Buffer) (count : Nat) (chars : List UInt32) : Buffer :=
  let start := buffer.done
  let buffer := buffer.mergeClusters buffer.next (buffer.next + count)
  let glyph := buffer.current
  let buffer := chars.foldl (init := (buffer, 1)) (fun (buffer, part) char =>
    let glyph := if chars.length == 1 then { glyph with char } else { glyph with char, part }
    (buffer.push glyph, part + 1)) |>.1
  { buffer with next := buffer.next + count } |>.mergeDone start buffer.done

/-- Finds the best spelling for each syllable. A tone mark goes before its syllable, unless it has no width. -/
private def prepare (face : Face) (buffer : Buffer) : Buffer :=
  (go buffer 0 false buffer.glyphs.size).restart
where
  hasNoWidth (char : UInt32) : Bool := face.has char && face.advance (face.glyph char) == 0
  /-- `start` is where the last syllable starts, if nothing has come after it. -/
  go (buffer : Buffer) (start : Nat) (hasSyllable : Bool) : (steps : Nat) → Buffer
    | 0 => buffer
    | steps + 1 =>
      if buffer.next ≥ buffer.glyphs.size then buffer
      else
        let char := buffer.current.char
        let charAt (i : Nat) : UInt32 := (buffer.glyphs[buffer.next + i]?.map (·.char)).getD 0
        let here := buffer.done
        let letters (buffer : Buffer) (count : Nat) (chars : List UInt32) : Buffer := go (spell buffer count chars) here true steps
        if char == 0x302E || char == 0x302F then
          if hasSyllable then
            let buffer := buffer.advance
            if hasNoWidth char then go buffer 0 false steps
            else
              let buffer := buffer.mergeDone start buffer.done
              let mark := buffer.at_ here
              let glyphs := (here - start).fold (init := buffer.glyphs) fun i _ glyphs => glyphs.set! (here - i) glyphs[here - i - 1]!
              go { buffer with glyphs := glyphs.set! start mark } 0 false steps
          else if face.has 0x25CC then
            let circle := { buffer.current with char := 0x25CC }
            let buffer := if hasNoWidth char then (buffer.push circle).advance else buffer.advance.push circle
            go buffer 0 false steps
          else go buffer.advance 0 false steps
        else if isLeading char && isVowel (charAt 1) then
          let last := charAt 2
          let hasLast := isTrailing last
          let count := if hasLast then 3 else 2
          let chars := if hasLast then [char, charAt 1, last] else [char, charAt 1]
          match compose? char (charAt 1) with
          | some syllable =>
            let whole := if hasLast then syllable + (last - 0x11A7) else syllable
            if (!hasLast || isComposed last) && face.has whole then letters buffer count [whole] else letters buffer count chars
          | none => letters buffer count chars
        else if isSyllable char then
          let isOpen := (char - 0xAC00) % 28 == 0
          let last := charAt 1
          if isOpen && isComposed last && face.has (char + (last - 0x11A7)) then letters buffer 2 [char + (last - 0x11A7)]
          else
            let isFollowed := isOpen && isTrailing last
            let parts := match decompose? char with
              | some (first, second) =>
                if isOpen then [first, second] else match decompose? first with
                  | some (first, vowel) => [first, vowel, second]
                  | none => []
              | none => []
            if (!face.has char || isFollowed) && parts.all face.has then
              if face.has char && isOpen then letters buffer 2 (parts ++ [last]) else letters buffer 1 parts
            else go buffer.advance here (face.has char) steps
        else go buffer.advance 0 false steps

def shaper : Shaper where
  stages := fun _ _ => #[Wish.some ["ljmo", "vjmo", "tjmo"]]
  -- Some fonts repeat the features for letters among the alternates that depend on their neighbours.
  overrides := #[{ tag := tag "calt", value := 0 }]
  markWidths := .kept
  steps := fun { face, map, .. } =>
    let masks := #[0, map.bit (tag "ljmo"), map.bit (tag "vjmo"), map.bit (tag "tjmo")]
    { prepare := prepare face
      spelling := { splitting := .needed }
      pick := (·.modifyAll fun glyph => { glyph with mask := glyph.mask ||| masks[glyph.part.toNat]! }) }

end Font.OpenType.Hangul

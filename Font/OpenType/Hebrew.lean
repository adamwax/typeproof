import Font.OpenType.Shaper

/-! Hebrew, whose points have an order of their own. -/

namespace Font.OpenType.Hebrew

/-- Letters with points that Unicode doesn't compose, but that older fonts have instead of a way to place the points. -/
private def pointed : List ((UInt32 × UInt32) × UInt32) :=
  let withDagesh := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 22, 23, 24, 25, 26].map
    fun (i : UInt32) => ((0x05D0 + i, 0x05BC), 0xFB30 + i)
  withDagesh ++ [((0x05D9, 0x05B4), 0xFB1D), ((0x05F2, 0x05B7), 0xFB1F), ((0x05D0, 0x05B7), 0xFB2E), ((0x05D0, 0x05B8), 0xFB2F),
    ((0x05D5, 0x05B9), 0xFB4B), ((0xFB2A, 0x05BC), 0xFB2C), ((0xFB2B, 0x05BC), 0xFB2D), ((0x05D1, 0x05BF), 0xFB4C),
    ((0x05DB, 0x05BF), 0xFB4D), ((0x05E4, 0x05BF), 0xFB4E), ((0x05E9, 0x05C1), 0xFB2A), ((0xFB49, 0x05C1), 0xFB2C),
    ((0x05E9, 0x05C2), 0xFB2B), ((0xFB49, 0x05C2), 0xFB2D)]

/-- Puts a meteg, or another mark below, before a sheva or hiriq that follows a patah or qamats. -/
private def reorder (start stop : Nat) (buffer : Buffer) : Buffer :=
  let isOne (i : Nat) (classes : List UInt8) : Bool := classes.contains (buffer.at_ i).combining
  match (List.range' start (stop - start - 2)).find? fun i =>
    isOne i [20, 21] && isOne (i + 1) [22, 23] && isOne (i + 2) [25, 220] with
  | some i => (buffer.mergeClusters (i + 1) (i + 3)).move (i + 1) (i + 2)
  | none => buffer

def shaper : Shaper where
  positioningScript? := tag "hebr"
  steps := fun { map, .. } =>
    let placesMarks := map.bit (tag "mark") != 0
    { spelling := {
        reorder
        compose := fun first second =>
          compose? first second <|> if placesMarks then none else pointed.lookup (first, second) } }

end Font.OpenType.Hebrew

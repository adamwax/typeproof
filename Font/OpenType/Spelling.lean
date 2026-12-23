import Font.OpenType.Buffer
import Font.OpenType.Face

/-!
Characters often have several spellings, such as a letter with an accent as one character or as two. Here a text gets the
spelling that its font has glyphs for, and its marks come in the same order however they were typed.
-/

namespace Font.OpenType

/-- When characters are taken apart. -/
inductive Splitting where
  /-- When the font doesn't have them. -/
  | needed
  /-- Also when marks follow. What the font has is put together again. -/
  | beforeMarks
  /-- Whenever the font has their parts. What it has is put together again. -/
  | always
deriving BEq

/-- How a script spells its characters. -/
structure Spelling where
  splitting : Splitting := .beforeMarks
  decompose : UInt32 → Option (UInt32 × UInt32) := decompose?
  compose : UInt32 → UInt32 → Option UInt32 := compose?
  /-- Changes the order of marks that follow each other. They are already sorted by their classes. -/
  reorder : (start stop : Nat) → Buffer → Buffer := fun _ _ buffer => buffer

namespace Spelling

def isSelector (char : UInt32) : Bool :=
  0xFE00 ≤ char && char ≤ 0xFE0F || 0xE0100 ≤ char && char ≤ 0xE01EF

/-- Whether it's a space whose width is known even if the font doesn't have it. -/
private def isKnownSpace (char : UInt32) : Bool :=
  char == 0x20 || char == 0xA0 || 0x2000 ≤ char && char ≤ 0x200A || char == 0x202F || char == 0x205F || char == 0x3000

/-- The parts of a character with their glyphs, if the font has all of them. It's not taken further apart than the font
needs if `isShort`, and otherwise as far as the font allows. -/
private def split? (spelling : Spelling) (face : Face) (isShort : Bool) :
    (depth : Nat) → (char : UInt32) → Option (List (UInt32 × GlyphId))
  | 0, _ => none
  | depth + 1, char => do
    let (first, second) ← spelling.decompose char
    let rest ← if second == 0 then some [] else match face.glyph second with
      | 0 => none
      | id => some [(second, id)]
    let whole := match face.glyph first with
      | 0 => none
      | id => some ((first, id) :: rest)
    if isShort && whole.isSome then whole
    else (split? spelling face isShort depth first).map (· ++ rest) <|> whole

/-- Finds other glyphs for a character, if the font doesn't have it or would rather have its parts. -/
private def look (spelling : Spelling) (face : Face) (isShort : Bool) (glyph : Glyph) : List Glyph :=
  if isShort && glyph.id != 0 then [glyph]
  else match spelling.split? face isShort 8 glyph.char with
    | some parts => parts.map fun (char, id) => { glyph.withChar char with id }
    | none =>
      if glyph.id != 0 then [glyph]
      else if isKnownSpace glyph.char && face.has 0x20 then
        [{ glyph with id := face.glyph 0x20, flags := glyph.flags ||| CharFlag.lostSpace }]
      -- The hyphen that doesn't break looks like the ordinary one.
      else if glyph.char == 0x2011 then [{ glyph with id := face.glyph 0x2010 }]
      else [glyph]

/-- Puts together the characters whose shape a variation selector changes. -/
private def lookVariants (face : Face) : List Glyph → List Glyph
  | glyph :: next :: rest =>
    if !isSelector next.char then glyph :: lookVariants face (next :: rest)
    else
      let found := match face.variant glyph.char next.char with
        | 0 => [glyph, { next with category := .cf, combining := 0 }]
        | id => [{ glyph with id }]
      have := (List.dropWhile_sublist (l := rest) (isSelector ·.char)).length_le
      found ++ rest.takeWhile (isSelector ·.char) ++ lookVariants face (rest.dropWhile (isSelector ·.char))
  | glyphs => glyphs
termination_by glyphs => glyphs.length
decreasing_by all_goals simp_all; try omega

/-- Sorts marks that follow each other by their classes. -/
private def sortMarks (spelling : Spelling) (buffer : Buffer) : Buffer :=
  buffer.forGroups (fun _ glyph => glyph.combining != 0) fun start stop buffer =>
    let start := if (buffer.at_ start).combining == 0 then start + 1 else start
    if stop ≤ start || start + 32 < stop then buffer
    else spelling.reorder start stop (buffer.sortBy (·.combining) start stop)

/-- Lookups pass over a combining grapheme joiner, unless it has kept marks from being sorted. -/
private def freeJoiners (glyphs : Array Glyph) : Array Glyph :=
  glyphs.mapIdx fun i glyph =>
    if glyph.char != 0x034F || i == 0 then glyph
    else match glyphs[i - 1]?, glyphs[i + 1]? with
      | some before, some after =>
        if after.combining == 0 || before.combining ≤ after.combining then
          { glyph with flags := glyph.flags &&& ~~~CharFlag.hidden }
        else glyph
      | _, _ => glyph

/-- Puts marks together with the letters before them where the font has the whole. -/
private def join (spelling : Spelling) (face : Face) (glyphs : Array Glyph) : Array Glyph := Id.run do
  let mut joined := #[]
  let mut base := 0
  for glyph in glyphs do
    if glyph.isUnicodeMark && !joined.isEmpty
        && (base + 1 == joined.size || joined.back!.combining < glyph.combining) then
      if let some char := spelling.compose joined[base]!.char glyph.char then
        let id := face.glyph char
        if id != 0 then
          joined := joined.modify base ({ ·.withChar char with id })
          continue
    joined := joined.push glyph
    if glyph.combining == 0 then base := joined.size - 1
  return joined

/-- Finds the glyphs for a text. -/
def spell (spelling : Spelling) (face : Face) (buffer : Buffer) : Buffer :=
  let isShort := spelling.splitting != .always
  let buffer := buffer.modifyAll fun glyph => { glyph with id := face.glyph glyph.char }
  -- Most texts have no marks, and the font has a glyph for each of their characters.
  if isShort && buffer.glyphs.all fun glyph => glyph.id != 0 && !glyph.isUnicodeMark then buffer
  else
    -- Each letter goes with the marks after it.
    let groups := buffer.glyphs.toList.splitBy fun _ glyph => glyph.isUnicodeMark
    let found := groups.flatMap fun
      | [glyph] => spelling.look face isShort glyph
      | group =>
        if group.any (isSelector ·.char) then lookVariants face group
        else group.flatMap (spelling.look face (spelling.splitting == .needed))
    let buffer := { buffer with glyphs := found.toArray }
    let isSimple := groups.all (·.length == 1)
    let buffer := if isSimple then buffer else spelling.sortMarks buffer
    let glyphs := freeJoiners buffer.glyphs
    { buffer with glyphs := if isSimple || spelling.splitting == .needed then glyphs else spelling.join face glyphs }

end Spelling

end Font.OpenType

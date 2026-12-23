import Font.OpenType.Substitution
import Font.OpenType.Positioning

/-! Applying lookups to a text. -/

namespace Font.OpenType

namespace Context

/-- How deep contextual lookups may call each other. -/
private def deepest : Nat := 64

/-- Applies a lookup to the next glyph, by the first of its parts that's about the glyph and what is around it. -/
private def applyOnce (context : Context) (lookup : Lookup) : (depth : Nat) → Shaping Bool
  | 0 => return false
  | depth + 1 => do
    let id := (← get).current.id
    for subtable in lookup.subtables do
      if subtable.digest.mayHave id then
        let some index := coverage? context.table.data subtable.coverage id | continue
        let isDone ← match subtable.action with
          | .context | .chain => context.applyRules (recurse depth) subtable index
          -- A lookup that goes backward through the text can't be called by others.
          | .reverse => if depth + 1 == deepest then context.substitute subtable index else return false
          | _ => if context.isPositioning then context.position subtable index else context.substitute subtable index
        if isDone then return true
    return false
where
  recurse (depth number : Nat) : Shaping Bool := do
    if (← get).budget == 0 then return false
    modify fun buffer => { buffer with budget := buffer.budget - 1 }
    let some lookup := context.table.lookups[number]? | return false
    applyOnce (context.withProps lookup.get.props) lookup.get depth

/-- Applies a lookup to a whole text. -/
def apply (context : Context) (lookup : Lookup) (buffer : Buffer) : Buffer :=
  if context.mask == 0 || !lookup.digest.mayMeet buffer.digest then buffer
  else
    let buffer := { buffer with lastBase := none, lastBaseUntil := 0 }
    let context := context.withProps lookup.props
    if lookup.isReverse then
      let count := buffer.glyphs.size
      count.fold (init := buffer) fun i _ buffer =>
        let i := count - 1 - i
        let buffer := { buffer with done := i, next := i }
        if isAbout context buffer.current then ((context.applyOnce lookup deepest).run buffer).2 else buffer
    else (forward context buffer.budget { buffer with done := 0, next := 0 }).restart
where
  isAbout (context : Context) (glyph : Glyph) : Bool :=
    lookup.digest.mayHave glyph.id && glyph.mask &&& context.mask != 0 && context.definitions.shows lookup.props glyph
  forward (context : Context) : (steps : Nat) → Buffer → Buffer
    | 0, buffer => buffer
    | steps + 1, buffer =>
      if buffer.next < buffer.glyphs.size then
        if isAbout context buffer.current then
          match (context.applyOnce lookup deepest).run buffer with
          | (true, buffer) => forward context steps buffer
          | (false, buffer) => forward context steps buffer.advance
        else forward context steps buffer.advance
      else buffer

end Context

end Font.OpenType

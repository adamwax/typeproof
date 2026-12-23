import Ps.Outlines

/-! Strings as the characters of a font, which can be put together from others. -/

namespace Ps

/-- A character of a string: the font that has it, and what its glyph goes by there. -/
structure Letter where
  face : Face
  /-- The number of the glyph's name, or the `numberKey` of its code or CID. -/
  glyph : Nat
  /-- Its code or CID in that font. -/
  code : Nat
  /-- The number that `widthshow` knows it by. -/
  whole : Nat

/-- The name that the encoding of a font has for a code. -/
def nameAt (face : Face) (code : Nat) : M Name := do
  match ← item face.encoding code with
  | .name name _ => if code < face.encoding.length then return name else notDefined
  | _ => notDefined

/-- The character that a code selects in a font without CIDs. -/
def letterAt (face : Face) (code whole : Nat) : M Letter := do
  let glyph ← if face.procedure.isSome && !face.isByName then pure (numberKey code) else nameAt face code
  return { face, glyph, code, whole }

/-- Whether a type of font is one with CIDs. -/
def isCidType (type : Int) : Bool := 9 ≤ type && type ≤ 11

/-- How far a string has been read. -/
structure Reading where
  position : Nat := 0
  /-- Which of its fonts a composite font stays with until the string says otherwise. -/
  chosen : Std.HashMap Nat Nat := {}

abbrev ReadM := StateT Reading M

def codeMapOf (map : Nat) : M CodeMap := do
  let some (.int number) ← entry? map "CodeMap" | fail "invalidfont"
  return (← get).around.codeMaps.getD number.toNat {}

/-- Reads the next character of a string in a composite font. `rest` is what the font above has left of the last byte, if
there is one. No character comes after a change of font at the end of the string. -/
partial def nextLetter (bytes : ByteArray) (font : Nat) (rest : Option Nat := none) : ReadM (Option Letter) := do
  let some (.int kind) ← entry? font "FMapType" | fail "invalidfont"
  spend 8
  let start := (← get).position - (if rest.isSome then 1 else 0)
  if start ≥ bytes.size then return none
  let next : ReadM Nat := do
    let { position, .. } ← get
    if position ≥ bytes.size then fail "rangecheck"
    modify ({ · with position := position + 1 })
    return (Pdf.Syntax.byteAt bytes position).toNat
  let special (name : String) (usual : Nat) : ReadM Nat := natParameter (some font) name usual
  let stayWith (part : Nat) : ReadM (Option Letter) := do
    modify fun reading => { reading with chosen := reading.chosen.insert font part }
    nextLetter bytes font
  let select (part code : Nat) (perPart : Nat := 256) : ReadM (Option Letter) :=
    descend part (some (.number code)) (part * perPart + code)
  if kind == 9 then
    let some (.dict map) ← entry? font "CMap" | fail "invalidfont"
    let map ← codeMapOf map
    spend (map.ranges.size / 16)
    let stop := min bytes.size (start + map.sizeAt bytes start)
    modify ({ · with position := stop })
    let code := Pdf.CMap.number (bytes.extract start stop)
    let (part, target) := map.select (stop - start) code
    return ← descend part target code
  let first ← match rest with
    | some rest => pure rest
    | none => next
  match kind with
  | 2 => select first (← next)
  | 3 =>
    if first == (← special "EscChar" 255) then stayWith (← next) else select ((← get).chosen.getD font 0) first
  | 4 => select (first / 128) (first % 128) 128
  | 5 =>
    let second ← next
    select (2 * first + second / 128) (second % 128) 128
  | 6 =>
    let some (.string sizes _) ← entry? font "SubsVector" | fail "invalidfont"
    let sizes ← bytesOf sizes
    let width := 1 + (Pdf.Syntax.byteAt sizes 0).toNat
    let mut code := first
    for _ in [1:width] do code := 256 * code + (← next)
    let mut part := 0
    while width * (part + 1) < sizes.size do
      let size := Pdf.CMap.number (sizes.extract (width * part + 1) (width * (part + 1) + 1))
      if code < size then break
      code := code - size
      part := part + 1
    select part code
  | 7 =>
    let escape ← special "EscChar" 255
    if first != escape then return ← select ((← get).chosen.getD font 0) first
    let part ← next
    if part != escape then return ← stayWith part
    stayWith (256 + (← next))
  | 8 =>
    if first == (← special "ShiftIn" 15) then stayWith 0
    else if first == (← special "ShiftOut" 14) then stayWith 1
    else select ((← get).chosen.getD font 0) first
  | _ => fail "invalidfont"
where
  /-- Goes on with one of the fonts that this one is put together from. -/
  descend (part : Nat) (target : Option Target) (whole : Nat) : ReadM (Option Letter) := do
    let some (.array encoding _) ← entry? font "Encoding" | fail "invalidfont"
    let some (.array parts _) ← entry? font "FDepVector" | fail "invalidfont"
    if part ≥ encoding.length then fail "rangecheck"
    let .int index ← item encoding part | fail "typecheck"
    if index < 0 || index ≥ parts.length then fail "rangecheck"
    let .dict below ← item parts index.toNat | fail "invalidfont"
    let some (.int type) ← entry? below "FontType" | fail "invalidfont"
    let code := match target with
      | some (.number code) => code
      | _ => 0
    if type == 0 then return ← nextLetter bytes below (some code)
    let above ← fontMatrix font
    if isCidType type then
      let (face, cid) ← openCid below code above
      return some { face, glyph := numberKey cid, code := cid, whole }
    let face ← openFace below above
    match target with
    | some (.number code) => letterAt face code whole
    | some (.name glyph) => return some { face, glyph, code, whole }
    | none => return some { face, glyph := ← notDefined, code, whole }

/-- Takes a string apart into characters of the current font. The bytes of a string in a CIDFont count as CIDs, as the
programs of Poppler need it within `cshow`. -/
partial def lettersOf (bytes : ByteArray) : M (Array Letter) := do
  let some font := (← graphics).font | fail "invalidfont"
  let some (.int type) ← entry? font "FontType" | fail "invalidfont"
  if type == 0 then
    let (letters, _) ← (go font #[]).run {}
    return letters
  if isCidType type then
    return ← bytes.data.mapM fun byte => do
      let (face, cid) ← openCid font byte.toNat {}
      return { face, glyph := numberKey cid, code := cid, whole := cid }
  let face ← openFace font
  bytes.data.mapM fun byte => letterAt face byte.toNat byte.toNat
where
  go (font : Nat) (letters : Array Letter) : ReadM (Array Letter) := do
    match ← nextLetter bytes font with
    | none => return letters
    | some letter => go font (letters.push letter)

end Ps

import Font.OpenType.CharacterTable
import Std.Data.HashMap

/-!
# Texts in both directions

Hebrew and Arabic run from right to left, but numbers and foreign words in them from left to right. Texts have all letters
in the order in which they are read. Unicode's bidirectional algorithm (Unicode Standard Annex #9) finds the order in which
they stand on a line. The comments name its rules.
-/

namespace Font.OpenType

private def mirrored : Thunk (Std.HashMap UInt32 UInt32) := .mk fun _ =>
  (Characters.rows (include_str "characters/mirrored.txt") 2).foldl (init := {}) fun map row =>
    (map.insert row[0]! row[1]!).insert row[1]! row[0]!

/-- The character that looks like the mirror image of `char`, if there is one. -/
def mirror? (char : UInt32) : Option UInt32 :=
  mirrored.get[char]?

/-- What a character means for the direction of a text. -/
enumeration BidiClass where
  l r al en es et an cs nsm bn b s ws on lre lro rle rlo pdf lri rli fsi pdi

namespace BidiClass

/-- Whether it's one of the characters without a direction that all later rules leave out (X9). -/
def isRemoved : BidiClass → Bool
  | lre | lro | rle | rlo | pdf | bn => true
  | _ => false

def isIsolate : BidiClass → Bool
  | lri | rli | fsi => true
  | _ => false

/-- Whether it takes its direction from the letters around it. -/
def isNeutral : BidiClass → Bool
  | b | s | ws | on | lri | rli | fsi | pdi => true
  | _ => false

/-- The direction that a letter or number gives to neutral characters next to it. -/
def strong? : BidiClass → Option BidiClass
  | l => some l
  | r | en | an => some r
  | _ => none

end BidiClass

namespace Bidi

private def runs : Thunk (Array UInt32 × Array BidiClass) := .mk fun _ =>
  (Characters.rows (include_str "characters/directions.txt") 2).map (fun run => (run[0]!, BidiClass.all[run[1]!.toNat]!))
    |>.unzip

def classOf (char : UInt32) : BidiClass :=
  let (starts, classes) := runs.get
  classes[lastUpTo starts char]!

/-- The opening brackets, each with the one that closes it. -/
private def brackets : Thunk (Array (UInt32 × UInt32)) := .mk fun _ =>
  (Characters.rows (include_str "characters/brackets.txt") 2).map fun row => (row[0]!, row[1]!)

/-- Two of the brackets have a second form that counts as the same. -/
private def plainBracket : UInt32 → UInt32
  | 0x2329 => 0x3008
  | 0x232A => 0x3009
  | char => char

/-- For each character that starts or ends an isolated part, where its other end is (BD9). -/
private def partners (classes : Array BidiClass) : Array (Option Nat) :=
  (classes.size.fold (init := (Array.replicate classes.size none, [])) fun i _ (found, open_) =>
    if classes[i].isIsolate then (found, i :: open_)
    else if classes[i] == .pdi then
      match open_ with
      | start :: open_ => ((found.set! start (some i)).set! i (some start), open_)
      | [] => (found, [])
    else (found, open_)).1

/-- The level of a text by its first letter, or `none` if there is none (P2, P3). -/
private def levelOf? (classes : Array BidiClass) (partners : Array (Option Nat)) (start stop : Nat) : Option Nat :=
  if start < stop then
    match classes[start]! with
    | .l => some 0
    | .r | .al => some 1
    | .lri | .rli | .fsi =>
      let next := (partners[start]!.getD stop)
      if start < next then levelOf? classes partners next stop else none
    | _ => levelOf? classes partners (start + 1) stop
  else none
termination_by stop - start

/-- A part of a text that explicit marks have given a level. -/
private structure Embedding where
  level : Nat
  /-- The class that all its characters get. -/
  forced : Option BidiClass := none
  isIsolate : Bool := false

/-- What is known at one place of a text about the parts around it. -/
private structure Nesting where
  /-- The parts, the innermost one first. -/
  embeddings : List Embedding
  outer : Embedding
  /-- How many isolates and embeddings are open that were too deep to count. -/
  lostIsolates : Nat := 0
  lostEmbeddings : Nat := 0

namespace Nesting

private def top (nesting : Nesting) : Embedding := nesting.embeddings.headD nesting.outer

/-- Opens a part at the next level of its direction (X2 to X5c). -/
private def push (nesting : Nesting) (isRightToLeft isIsolate : Bool) (forced : Option BidiClass := none) : Nesting :=
  let level := nesting.top.level
  let level := if level % 2 == (if isRightToLeft then 1 else 0) then level + 2 else level + 1
  if level ≤ 125 && nesting.lostIsolates == 0 && nesting.lostEmbeddings == 0 then
    { nesting with embeddings := { level, forced, isIsolate } :: nesting.embeddings }
  else if isIsolate then { nesting with lostIsolates := nesting.lostIsolates + 1 }
  else if nesting.lostIsolates == 0 then { nesting with lostEmbeddings := nesting.lostEmbeddings + 1 }
  else nesting

/-- Closes an isolate with all that is open inside (X6a). -/
private def popIsolate (nesting : Nesting) : Nesting :=
  if nesting.lostIsolates > 0 then { nesting with lostIsolates := nesting.lostIsolates - 1 }
  else match nesting.embeddings.dropWhile (!·.isIsolate) with
    | [] => nesting
    | _ :: embeddings => { nesting with embeddings, lostEmbeddings := 0 }

/-- Closes an embedding (X7). -/
private def popEmbedding (nesting : Nesting) : Nesting :=
  if nesting.lostIsolates > 0 then nesting
  else if nesting.lostEmbeddings > 0 then { nesting with lostEmbeddings := nesting.lostEmbeddings - 1 }
  else match nesting.embeddings with
    | { isIsolate := false, .. } :: embeddings => { nesting with embeddings }
    | _ => nesting

end Nesting

/-- The level that explicit marks give each character, and its class (X1 to X8). -/
private def explicitLevels (classes : Array BidiClass) (level : Nat) : Array (Nat × BidiClass) :=
  (classes.size.fold (init := (Array.mkEmpty classes.size, ({ embeddings := [], outer := { level } } : Nesting)))
    fun i _ (found, nesting) =>
      let kind := classes[i]
      let place (nesting : Nesting) : Nat × BidiClass := (nesting.top.level, nesting.top.forced.getD kind)
      match kind with
      | .lre => (found.push (place nesting), nesting.push false false)
      | .rle => (found.push (place nesting), nesting.push true false)
      | .lro => (found.push (place nesting), nesting.push false false (some .l))
      | .rlo => (found.push (place nesting), nesting.push true false (some .r))
      | .lri => (found.push (place nesting), nesting.push false true)
      | .rli => (found.push (place nesting), nesting.push true true)
      | .pdi =>
        let nesting := nesting.popIsolate
        (found.push (place nesting), nesting)
      | .pdf => (found.push (place nesting), nesting.popEmbedding)
      | .b => (found.push (level, .b), nesting)
      | _ => (found.push (place nesting), nesting)).1

/-- The parts of a text at one level each, where an isolate leaves a hole in the part around it (BD13). Each has the places
of its characters. -/
private def sequences (classes : Array BidiClass) (partners : Array (Option Nat)) (levels : Array Nat) : Array (Array Nat) :=
  let places := (Array.range classes.size).filter fun i => !classes[i]!.isRemoved
  let (found, last) := places.foldl (init := (#[], #[])) fun (found, run) i =>
    match run.back? with
    | some before => if levels[before]! == levels[i]! then (found, run.push i) else (found.push run, #[i])
    | none => (found, #[i])
  let runs := if last.isEmpty then found else found.push last
  -- An isolate's end goes on with the part that its start was in.
  runs.foldl (init := #[]) fun sequences run =>
    match partners[run[0]!]!.filter fun _ => classes[run[0]!]! == .pdi with
    | none => sequences.push run
    | some start =>
      match sequences.findIdx? (·.back? == some start) with
      | some i => sequences.modify i (· ++ run)
      | none => sequences.push run

/-- Finds the direction of numbers and of the signs around them (W1 to W7). `before` is that of the text before the
sequence. -/
private def resolveWeak (classes : Array BidiClass) (before : BidiClass) : Array BidiClass := Id.run do
  let mut found := classes
  let mut previous := before
  for h : i in [0:classes.size] do
    if classes[i] == .nsm then found := found.set! i (if previous.isIsolate || previous == .pdi then .on else previous)
    previous := found[i]!
  let mut letter := before
  for i in [0:found.size] do
    match found[i]! with
    | .en => if letter == .al then found := found.set! i .an
    | .al =>
      letter := .al
      found := found.set! i .r
    | .l => letter := .l
    | .r => letter := .r
    | _ => pure ()
  for i in [1:found.size - 1] do
    let around := found[i - 1]!
    if around == found[i + 1]! then
      if found[i]! == .es && around == .en || found[i]! == .cs && (around == .en || around == .an) then
        found := found.set! i around
  -- Signs such as those for money and percent belong to the number that they touch.
  for i in [1:found.size] do
    if found[i]! == .et && found[i - 1]! == .en then found := found.set! i .en
  for i in (List.range (found.size - 1)).reverse do
    if found[i]! == .et && found[i + 1]! == .en then found := found.set! i .en
  letter := before
  for i in [0:found.size] do
    match found[i]! with
    | .es | .et | .cs => found := found.set! i .on
    | .en => if letter == .l then found := found.set! i .l
    | .l => letter := .l
    | .r => letter := .r
    | _ => pure ()
  return found

/-- The pairs of brackets, in the order of the opening ones (BD16). -/
private def pairs (chars : Array UInt32) (classes : Array BidiClass) : List (Nat × Nat) :=
  let (found, _) := chars.size.fold (init := (([] : List (Nat × Nat)), some ([] : List (UInt32 × Nat)))) fun i _ (found, open_) =>
    match open_ with
    | none => (found, none)
    | some stack =>
      let char := chars[i]
      if classes[i]! != .on then (found, open_)
      else if let some (_, last) := brackets.get.find? (·.1 == char) then
        if stack.length == 63 then (found, none) else (found, some ((plainBracket last, i) :: stack))
      else if brackets.get.any (·.2 == char) then
        match stack.dropWhile (·.1 != plainBracket char) with
        | (_, start) :: rest => ((start, i) :: found, some rest)
        | [] => (found, open_)
      else (found, open_)
  found.mergeSort (·.1 ≤ ·.1)

/-- Finds the direction of brackets by what is between them (N0). `marks` says which characters are marks, which follow the
bracket before them. -/
private def resolveBrackets (chars : Array UInt32) (classes : Array BidiClass) (marks : Array Bool)
    (own before : BidiClass) : Array BidiClass :=
  (pairs chars classes).foldl (init := classes) fun classes (start, stop) =>
    let inside := (classes.extract (start + 1) stop).filterMap (·.strong?)
    let set (kind : BidiClass) : Array BidiClass := [start, stop].foldl (init := classes) fun classes i =>
      let count := ((marks.extract (i + 1) marks.size).takeWhile id).size
      (count + 1).fold (init := classes) fun k _ classes => classes.set! (i + k) kind
    if inside.contains own then set own
    else if inside.isEmpty then classes
    else set (((classes.extract 0 start).reverse.findSome? (·.strong?)).getD before)

/-- Gives neutral characters a direction, which is that of the letters on both sides if these agree, and else that of the
level (N1, N2). -/
private def resolveNeutral (classes : Array BidiClass) (own before after : BidiClass) : Array BidiClass := Id.run do
  let mut found := classes
  let mut left := before
  for i in [0:classes.size] do
    if let some kind := classes[i]!.strong? then left := kind
    else
      let right := ((classes.extract i classes.size).findSome? (·.strong?)).getD after
      found := found.set! i (if left == right then left else own)
  return found

/-- The level of each character in a part of a text (W1 to I2). `level` is what the marks around the part give it, and `before` and `after` are the
directions of what is on both sides. -/
private def resolve (chars : Array UInt32) (classes : Array BidiClass) (marks : Array Bool) (level : Nat)
    (before after : BidiClass) : Array Nat :=
  let own : BidiClass := if level % 2 == 0 then .l else .r
  let classes := resolveBrackets chars (resolveWeak classes before) marks own before
  (resolveNeutral classes own before after).map fun kind => level + match kind with
    | .l => level % 2
    | .r => 1 - level % 2
    | _ => if level % 2 == 0 then 2 else 1

/-- The level of each character of a text without marks for its direction. The browser client uses this and none of what `Outline` needs, which would
nearly double the code. -/
def levels (text : Array UInt32) : Array Nat :=
  let classes := text.map classOf
  let level := (classes.findSome? fun | .l => some 0 | .r | .al => some 1 | _ => none).getD 0
  let side : BidiClass := if level == 0 then .l else .r
  resolve text classes (classes.map (· == .nsm)) level side side

/-- What marks in a text say of its levels. -/
structure Outline where
  /-- The level of the text itself. Even levels run from left to right, and odd ones from right to left. -/
  level : Nat
  chars : Array UInt32
  classes : Array BidiClass
  partners : Array (Option Nat)
  /-- The level that marks give each character, and the class that it has there. -/
  explicit : Array (Nat × BidiClass)

/-- Reads the marks. `fallback` is the level of a text without letters. -/
def Outline.of (chars : Array UInt32) (fallback : Nat) (level? : Option Nat := none) : Outline :=
  let classes := chars.map classOf
  let partners := Bidi.partners classes
  let level := level?.getD ((levelOf? classes partners 0 classes.size).getD fallback)
  -- An isolate that doesn't say its direction has that of its first letter (X5c).
  let classes := classes.mapIdx fun i kind =>
    if kind != .fsi then kind
    else if levelOf? classes partners (i + 1) (partners[i]!.getD classes.size) == some 1 then .rli else .lri
  { level, chars, classes, partners, explicit := explicitLevels classes level }

namespace Outline

variable (outline : Outline)

/-- The level of each character. -/
def levels : Array Nat :=
  let { level, chars, classes, partners, explicit } := outline
  let explicitLevel (i : Nat) : Nat := (explicit[i]!).1
  let resolved := (sequences classes partners (explicit.map (·.1))).foldl (init := explicit.map (·.1)) fun found places =>
    let first := places[0]!
    let last := places.back!
    let own := explicitLevel first
    let sideOf (level : Nat) : BidiClass := if (max own level) % 2 == 0 then .l else .r
    let isKept (i : Nat) : Bool := !classes[i]!.isRemoved
    let before := sideOf (((List.range first).reverse.find? isKept).elim level explicitLevel)
    let after := sideOf <|
      if classes[last]!.isIsolate then level
      else (((List.range classes.size).drop (last + 1)).find? isKept).elim level explicitLevel
    let levels := resolve (places.map (chars[·]!)) (places.map fun i => (explicit[i]!).2) (places.map (classes[·]! == .nsm)) own before after
    (places.zip levels).foldl (init := found) fun found (i, level) => found.set! i level
  -- Spaces at the end of a text or before a tab have the level of the text (L1). Characters without a direction go with the
  -- next one, as in ICU.
  (classes.size.foldRev (init := (resolved, true)) fun i _ (found, isEnd) =>
    let kind := classes[i]
    if kind == .b || kind == .s then (found.set! i level, true)
    else if isEnd && (kind == .ws || kind.isIsolate || kind == .pdi || kind.isRemoved) then (found.set! i level, true)
    else (if kind.isRemoved then found.set! i found[i + 1]! else found, false)).1

/-- Whether the text runs from right to left as a whole, if nothing in it asks for the other direction. As ICU does, this looks
at the characters as they are, and then at what the marks make of them. -/
def isRightToLeft? : Option Bool :=
  let { level, classes, explicit, .. } := outline
  let parts := classes.zip explicit
  (decide classes #[level]).or <|
    decide (parts.map fun (kind, _, new) => if kind.isRemoved then .bn else new)
      ((parts.filterMap fun (kind, level, _) => if kind.isRemoved then none else some level).push level)
where
  decide (classes : Array BidiClass) (levels : Array Nat) : Option Bool :=
    let hasOne (kinds : List BidiClass) : Bool := classes.any kinds.contains
    let canBeTurned (kind : BidiClass) : Bool := kind.isNeutral || kind.isRemoved || [.es, .et, .cs].contains kind
    let hasLeft := levels.any (· % 2 == 1) || hasOne [.r, .al, .rle, .rlo, .rli] || hasOne [.an] && classes.any canBeTurned
    let hasRight := levels.any (· % 2 == 0) || hasOne [.l, .en, .an, .lre, .lro, .lri]
    if !hasLeft then some false else if !hasRight then some true else none

end Outline

/-- A part of a text that runs in one direction. -/
structure Run where
  start : Nat
  stop : Nat
  isRightToLeft : Bool
deriving Repr, BEq, Inhabited

/-- Splits a text at changes of its level, and puts the parts in the order in which they stand on the line (L2). -/
def order (levels : Array Nat) : Array Run :=
  let parts := levels.size.fold (init := (#[] : Array (Nat × Run))) fun i _ parts =>
    match parts.back? with
    | some (level, run) =>
      if level == levels[i] then parts.set! (parts.size - 1) (level, { run with stop := i + 1 })
      else parts.push (levels[i], { start := i, stop := i + 1, isRightToLeft := levels[i] % 2 == 1 })
    | none => parts.push (levels[i], { start := i, stop := i + 1, isRightToLeft := levels[i] % 2 == 1 })
  let highest := levels.foldl max 0
  let turned := (List.range highest).reverse.foldl (init := parts.toList) fun parts below =>
    -- Everything above this level is turned around.
    (parts.splitBy fun one other => (below < one.1) == (below < other.1)).flatMap fun group =>
      if group.head?.any (below < ·.1) then group.reverse else group
  (turned.map (·.2)).toArray

/-- Whether a character is in one of the blocks that have all those that run from right to left or start such a part. -/
private def mayTurn (char : UInt32) : Bool :=
  char ≥ 0x590 && (char < 0x900 || 0x200F ≤ char && char < 0x206A || 0xFB1D ≤ char && char < 0xFF00
    || 0x10800 ≤ char && char < 0x11000 || 0x1E800 ≤ char && char < 0x1F000)

/-- The parts of a text that run in one direction each, from left to right. `isRightToLeft` is for texts without letters. -/
def split (text : Array UInt32) (isRightToLeft : Bool) : Array Run :=
  let whole (isRightToLeft : Bool) : Array Run := #[{ start := 0, stop := text.size, isRightToLeft }]
  if !isRightToLeft && !text.any mayTurn then whole false
  else
    let outline := Outline.of text (if isRightToLeft then 1 else 0)
    outline.isRightToLeft?.elim (order outline.levels) whole

end Bidi

end Font.OpenType

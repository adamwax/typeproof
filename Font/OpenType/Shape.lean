import Font.OpenType.Arabic
import Font.OpenType.Bidi
import Font.OpenType.Fallback
import Font.OpenType.Hangul
import Font.OpenType.Hebrew
import Font.OpenType.Indic
import Font.OpenType.Kerning
import Font.OpenType.Khmer
import Font.OpenType.Metamorphosis
import Font.OpenType.Myanmar
import Font.OpenType.Script
import Font.OpenType.Thai
import Font.OpenType.Universal

/-!
# Shaping

Turns a text into glyphs, and says where each of them goes. This does what HarfBuzz does, so that texts come out as in
XeTeX, which leaves it to that library. The code is a port of HarfBuzz 12.3.2, whose licence is in `COPYING`.
-/

namespace Font.OpenType

private def isRegionalIndicator (char : UInt32) : Bool := char - 0x1F1E6 < 26

/-- The glyphs that a text starts with. Characters that belong together share the cluster of the first of them, which is
its place in the text. -/
private def Glyph.ofText (text : Array UInt32) (mask : UInt32) : Array Glyph :=
  text.foldl (init := .emptyWithCapacity text.size) fun glyphs char =>
    let glyph : Glyph := Glyph.withChar { char, mask, cluster := glyphs.size.toUInt32 } char
    match glyphs.back? with
    | none => glyphs.push { glyph with flags := if isExtending char then glyph.flags ||| CharFlag.continuation else glyph.flags }
    | some before =>
      let isContinuation := glyph.has CharFlag.continuation || isExtending char
        || isRegionalIndicator char && isRegionalIndicator before.char && !before.has CharFlag.continuation
        || before.char == 0x200D && (traits char).isPictographic
      if isContinuation then
        glyphs.push { glyph with cluster := before.cluster, flags := glyph.flags ||| CharFlag.continuation }
      else glyphs.push glyph
where
  /-- Joiners, skin colours, the marks of narrow Katakana, and tags, which say which flag an emoji is. -/
  isExtending (char : UInt32) : Bool :=
    char == 0x200D || char - 0x1F3FB < 5 || char - 0xFF9E < 2 || char - 0xE0020 < 96

/-- The shaper for a script, if it has one of its own. `name` is what the font calls it. A font that doesn't know the script gets no
help with it, except for Arabic. -/
private def Shaper.ofScript? (script : Tag) (direction : Direction) (name : Tag) : Option Shaper :=
  let isOne (scripts : String) : Bool := (Pdf.words scripts).any (tag · == script)
  let isKnown := name != tag "DFLT" && name != tag "latn"
  if isOne "Arab" || isOne "Syrc" && name != tag "DFLT" then if direction.isHorizontal then Arabic.shaper else none
  else if isOne "Thai Laoo" then Thai.shaper
  else if isOne "Hang" then Hangul.shaper
  else if isOne "Hebr" then Hebrew.shaper
  else if isOne "Khmr" then Khmer.shaper
  -- The encoding Zawgyi has the letters in the order in which they are written.
  else if isOne "Qaag" then
    some { markWidths := .kept, hasFallback := false, steps := fun _ => { spelling := { splitting := .needed } } }
  else if !isKnown then none
  else if isOne "Beng Deva Gujr Guru Knda Mlym Orya Taml Telu" then
    if name.toUInt8 == 0x33 then Universal.shaper else Indic.shaper
  -- The name `mymr` is from before there was a specification.
  else if isOne "Mymr" then if name == tag "mymr" then none else Myanmar.shaper
  else if isOne
    "Adlm Ahom Bali Batk Berf Bhks Brah Bugi Buhd Cakm Cham Chrs Cpmn Diak Dogr Dupl Egyp Elym Gara Gong Gonm Gran
    Gukh Hano Hmng Hmnp Java Kali Kawi Khar Khoj Kits Krai Kthi Lana Lepc Limb Mahj Maka Mand Mani Marc Medf Modi Mong
    Mtei Mult Nagm Nand Newa Nkoo Onao Ougr Phag Phlp Plrd Rjng Rohg Saur Shrd Sidd Sidt Sind Sinh Sogd Sogo Soyo Sund
    Sunu Sylo Tagb Takr Tale Tavt Tayo Tfng Tglg Tibt Tirh Tnsa Todr Tols Toto Tutg Vith Wcho Yezi Zanb"
    then Universal.shaper
  else none

/-- A font that is ready for texts of one kind. -/
structure Plan where
  setting : Setting
  shaper : Shaper
  steps : Steps
  /-- What replaces glyphs in fonts for Apple's computers, where it takes the place of `GSUB`. -/
  metamorphosis? : Option (Array Metamorphosis.Part)
  /-- Whether `GPOS` places the glyphs, and what the older tables add to that. -/
  usesPositioning : Bool
  kerning : Kerning
  tracking : Int32
  /-- Whether the font leaves it open where marks go. -/
  leavesMarks : Bool

namespace Plan

/-- The features that a text gets if nothing else is asked for, and those that are. -/
private def stages (direction : Direction) (own : Array (Array Wish)) (more : Array Wish) : Array (Array Wish) :=
  let first := match direction with
    | .leftToRight => Wish.all ["ltra", "ltrm"]
    | .rightToLeft => Wish.all ["rtla"] ++ Wish.some ["rtlm"]
    | _ => #[]
  let first := first ++ Wish.some ["frac", "numr", "dnom"] ++ #[{ tag := tag "rand", value := 255, isRandom := true }]
  let marks := (Wish.all ["mark", "mkmk"]).map ({ · with passesJoiners := false, passesNonJoiners := false })
  let last := Wish.all ["abvm", "blwm", "ccmp", "locl", "rlig"] ++ marks ++
    if direction.isHorizontal then
      (Wish.all ["calt", "clig", "curs", "dist", "liga", "rclt"]).push { tag := tag "kern", hasFallback := true }
    else #[{ tag := tag "vert", isSoughtEverywhere := true }]
  let own := (own.modify 0 (first ++ ·)).modify (own.size - 1) (· ++ last ++ more)
  #[Wish.all ["rvrn"]] ++ own

private def kernTag (direction : Direction) : Tag := tag (if direction.isHorizontal then "kern" else "vkrn")

/-- Gets a font ready for a script, by its name in ISO 15924, and a language, by its name in OpenType. `features` are asked
for in addition to the usual ones, or switched off by a value of 0. -/
def make (face : Face) (script language : Tag) (direction : Direction) (features : Array (Tag × UInt32)) : Plan :=
  let { substitution, positioning, .. } := face
  let (scripts, languages) := (Script.tags script, languageTags language)
  let part := substitution.choose scripts languages
  let positioningPart := positioning.choose scripts languages
  let metamorphosis? := if direction.isHorizontal || !substitution.isPresent then Metamorphosis.parts? face direction features else none
  let shaper := match Shaper.ofScript? script direction part.script with
    | none => {}
    -- Such a font does by itself what a script needs.
    | some shaper => if metamorphosis?.isSome then { hasFallback := shaper.hasFallback, markWidths := .kept } else shaper
  let has (tag : Tag) : Bool :=
    (substitution.partFeatures part ++ positioning.partFeatures positioningPart).any (·.1 == tag)
  let asked := features.map fun (tag, value) => ({ tag, value } : Wish)
  let map := FeatureMap.ofStages face part positioningPart
    (stages direction (shaper.stages script has) (asked ++ shaper.overrides))
  let setting := { face, script, direction, map }
  let kerx? := Kerning.read? face true
  let usesPositioning := positioning.isPresent && shaper.positioningScript?.all (· == positioningPart.script)
    && (kerx?.isNone || metamorphosis?.isNone && substitution.isPresent)
  let isKerned := usesPositioning && (map.feature? (kernTag direction)).any (·.inPositioning.isSome)
  let kern := if isKerned || kerx?.isSome || !shaper.hasFallback then {} else (Kerning.read? face false).getD {}
  let usesKerx := kerx?.isSome && !isKerned
  let shaper := if usesKerx || kern.hasMachine then { shaper with markWidths := .kept } else shaper
  { setting, shaper, steps := shaper.steps setting, metamorphosis?, usesPositioning
    kerning := if usesPositioning then kern else kerx?.getD kern
    tracking := face.tracking direction.isHorizontal
    leavesMarks := !usesPositioning && !usesKerx && !kern.goesAcross }

variable (plan : Plan)

/-- Whether marks are put where they look right. -/
private def placesMarks : Bool := plan.leavesMarks && plan.shaper.hasFallback

/-- Turns a text around that runs against its script, since fonts expect the script's own direction. Numbers and flags
run from left to right in all scripts. -/
private def straighten (buffer : Buffer) : Buffer :=
  let { script, .. } := plan.setting
  let isLetter (glyph : Glyph) : Bool :=
    match glyph.category with
    | .ll | .lm | .lo | .lt | .lu => true
    | _ => false
  let isNumber : Bool :=
    buffer.glyphs.any (fun glyph => glyph.category == .nd || isRegionalIndicator glyph.char) && !buffer.glyphs.any isLetter
  let isStraight := match buffer.direction with
    | .leftToRight => Script.isRightToLeft? script != some true || isNumber
    | .rightToLeft => Script.isRightToLeft? script != some false
    | .topToBottom => true
    | .bottomToTop => false
  if isStraight then buffer
  else { buffer.reverseGroups fun _ glyph => glyph.has CharFlag.continuation with direction := buffer.direction.reverse }

/-- The form that punctuation has in columns. -/
private def upright? (char : UInt32) : Option UInt32 :=
  [(0x2013, 0xFE32), (0x2014, 0xFE31), (0x2025, 0xFE30), (0x2026, 0xFE19), (0x3001, 0xFE11), (0x3002, 0xFE12),
    (0x3008, 0xFE3F), (0x3009, 0xFE40), (0x300A, 0xFE3D), (0x300B, 0xFE3E), (0x300C, 0xFE41), (0x300D, 0xFE42),
    (0x300E, 0xFE43), (0x300F, 0xFE44), (0x3010, 0xFE3B), (0x3011, 0xFE3C), (0x3014, 0xFE39), (0x3015, 0xFE3A),
    (0x3016, 0xFE17), (0x3017, 0xFE18), (0xFE4F, 0xFE34), (0xFF01, 0xFE15), (0xFF08, 0xFE35), (0xFF09, 0xFE36),
    (0xFF0C, 0xFE10), (0xFF1A, 0xFE13), (0xFF1B, 0xFE14), (0xFF1F, 0xFE16), (0xFF3B, 0xFE47), (0xFF3D, 0xFE48),
    (0xFF3F, 0xFE33), (0xFF5B, 0xFE37), (0xFF5D, 0xFE38)].lookup char

/-- Takes the characters whose shape depends on the direction from the other side, or leaves that to the font. -/
private def turnCharacters (buffer : Buffer) : Buffer :=
  let { face, direction, map, .. } := plan.setting
  let swap (glyph : Glyph) (other : Option UInt32) (mask : UInt32) : Glyph :=
    match other.filter face.has with
    | some char => { glyph with char }
    | none => { glyph with mask := glyph.mask ||| mask }
  let buffer :=
    if direction.isBackward then buffer.modifyAll fun glyph => swap glyph (mirror? glyph.char) (map.bit (tag "rtlm"))
    else buffer
  if !direction.isHorizontal && map.mask (tag "vert") == 0 then buffer.modifyAll fun glyph => swap glyph (upright? glyph.char) 0
  else buffer

/-- Picks the digits around a fraction slash for the features that make fractions. -/
private def pickFractions (buffer : Buffer) : Buffer :=
  let { map, .. } := plan.setting
  let whole := map.bit (tag "frac")
  let above := map.bit (tag "numr")
  let below := map.bit (tag "dnom")
  if !(whole != 0 || above != 0 && below != 0) || !buffer.glyphs.any (·.char == 0x2044) then buffer
  else
    let (before, after) := if buffer.direction.isBackward then (below, above) else (above, below)
    let isDigit (glyph : Glyph) : Bool := glyph.category == .nd
    let groups := buffer.glyphs.toList.splitBy fun one other => isDigit one && isDigit other
    let rec pick : List (List Glyph) → List (List Glyph)
      | first :: [slash] :: last :: rest =>
        if slash.char == 0x2044 && first.head?.any isDigit && last.head?.any isDigit then
          let add (mask : UInt32) (glyph : Glyph) : Glyph := { glyph with mask := glyph.mask ||| mask ||| whole }
          first.map (add before) :: [add 0 slash] :: last.map (add after) :: pick rest
        else first :: pick ([slash] :: last :: rest)
      | group :: rest => group :: pick rest
      | [] => []
    { buffer with glyphs := (pick groups).flatten.toArray }

/-- Sorts the glyphs as lookups see them. -/
private def classify (buffer : Buffer) : Buffer :=
  let { definitions, .. } := plan.setting.face
  buffer.modifyAll fun glyph => { glyph with
    ligature := 0
    props :=
      if definitions.hasClasses then definitions.props glyph.id
      else if glyph.category == .mn && !glyph.has CharFlag.ignorable then GlyphProps.mark
      else GlyphProps.base }

private def substitute (buffer : Buffer) : Buffer :=
  let { face, map, .. } := plan.setting
  match plan.metamorphosis? with
  | some parts =>
    let buffer := Metamorphosis.apply parts face.definitions buffer
    (if plan.usesPositioning then buffer.remove Glyph.isGone else buffer).updateDigest
  | none => map.substitutions.size.fold (init := buffer.updateDigest) fun stage _ buffer =>
    let buffer := PlannedLookup.applyAll map.substitutions[stage] face false buffer
    if stage == 0 then buffer else (plan.steps.afterStage (stage - 1) buffer).updateDigest

private def position (buffer : Buffer) : Buffer :=
  let { face, map, script, direction } := plan.setting
  let isHorizontal := buffer.direction.isHorizontal
  let buffer := { buffer with positions := buffer.glyphs.map fun (glyph : Glyph) =>
    if isHorizontal then { xAdvance := face.advance glyph.id } else { yAdvance := -face.downAdvance glyph.id } }
  let buffer := buffer.widenSpaces face
  let areMoved := plan.leavesMarks && plan.metamorphosis?.isNone && !buffer.direction.isBackward
  let dropWidths (time : MarkWidths) (buffer : Buffer) : Buffer :=
    if plan.shaper.markWidths == time then buffer.dropWidths areMoved Glyph.isMark 0 buffer.glyphs.size else buffer
  let buffer := dropWidths .droppedFirst buffer
  let buffer := if plan.usesPositioning then PlannedLookup.applyAll map.positionings face true buffer else buffer
  let buffer := plan.kerning.apply face (map.mask (kernTag direction)) buffer
  let buffer := if plan.tracking == 0 then buffer else buffer.track plan.tracking
  let buffer := dropWidths .droppedLast buffer
  let buffer := buffer.glyphs.size.fold (init := buffer) fun i _ buffer =>
    if !(buffer.at_ i).isIgnorable then buffer
    else buffer.modifyPosition i fun place =>
      if isHorizontal then { place with xAdvance := 0, yAdvance := 0, xOffset := 0 }
      else { place with xAdvance := 0, yAdvance := 0, yOffset := 0 }
  let buffer := buffer.settleAttachments
  if !plan.placesMarks then buffer
  else
    let isLeftToRight := if direction.isHorizontal then direction == .leftToRight else Script.isRightToLeft? script != some true
    buffer.placeMarks face isLeftToRight areMoved

/-- Hides characters that nothing is to be seen of. -/
private def hide (buffer : Buffer) : Buffer :=
  let buffer := if plan.metamorphosis?.isSome then buffer.remove Glyph.isGone else buffer
  match plan.setting.face.glyph 0x20 with
  | 0 => buffer.remove Glyph.isIgnorable
  | id => buffer.modifyAll fun glyph => if glyph.isIgnorable then { glyph with id } else glyph

/-- Shapes a text. `before` and `after` have the characters next to it, the nearest ones first, which some letters are
joined to. The glyphs come in the order in which they are drawn. -/
def shape (text : Array UInt32) (before after : Array UInt32 := #[]) : Buffer :=
  let { face, map, direction, .. } := plan.setting
  let { steps, .. } := plan
  let buffer := plan.straighten {
    glyphs := Glyph.ofText text map.globalMask, direction, before, after
    budget := max 65536 (4096 * text.size), limit := max 65536 (256 * text.size) }
  let buffer := plan.turnCharacters (steps.prepare buffer)
  let buffer := steps.spelling.spell face buffer
  let buffer := steps.pick (plan.pickFractions buffer)
  let buffer := if plan.placesMarks then buffer.modifyAll .withPlace else buffer
  let buffer := plan.position (plan.substitute (plan.classify buffer))
  let buffer := if buffer.direction.isBackward then buffer.reverse else buffer
  { steps.finish (plan.hide buffer) with direction }

end Plan

end Font.OpenType

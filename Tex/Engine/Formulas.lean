import Tex.Engine.MathBoxes
import Tex.Engine.MathCharacters

/-!
# Typesetting formulas (§719–§767)

`mlistToHlist` turns the mlist at `curMlist` into an hlist, which it leaves after `tempHead`. The style is `curStyle`,
and `mlistPenalties` says whether to add penalties where a line may be broken. It goes through the mlist twice: first it
translates every noad into an hlist of its own, and then it joins these with the space that belongs between them.
-/

namespace Tex.Engine

/-! ## Nodes (§730–§732) -/

/-- §731. Turns the choice node `q` into a style node that is followed by the mlist for the current style. -/
private def makeChoice (q : Pointer) : Proc Unit := proc do
  let chooseMlist (get : Pointer → TexM Pointer) (set : Pointer → Pointer → TexM Unit) : TexM Pointer := do
    let p ← get q
    set q null
    return p
  let style ← curStyle.get
  let p ←
    if style < textStyle then chooseMlist displayMlist setDisplayMlist
    else if style < scriptStyle then chooseMlist textMlist setTextMlist
    else if style < scriptScriptStyle then chooseMlist scriptMlist setScriptMlist
    else chooseMlist scriptScriptMlist setScriptScriptMlist
  flushNodeList (← displayMlist q)
  flushNodeList (← textMlist q)
  flushNodeList (← scriptMlist q)
  flushNodeList (← scriptScriptMlist q)
  setKind q styleNode style
  setWidth q 0
  setDepth q 0
  if p != null then
    let z ← link q
    setLink q p
    setLink (← lastInList p) z

/-- §732. Converts the glue node `q` from mu to points, or removes the glue or kern after it if it is a `\nonscript` in
a small size. -/
private def convertGlue (q : Pointer) : Proc Unit := proc do
  let kind ← subtype q
  if kind == muGlue then
    let x ← gluePtr q
    let y ← mathGlue x (← curMu.get)
    deleteGlueRef x
    setGluePtr q y
    setSubtype q normal
  else if kind == condMathGlue && (← curSize.get) != textSize then
    let p ← link q
    if p != null && ((← type p) == glueNode || (← type p) == kernNode) then
      setLink q (← link p)
      setLink p null
      flushNodeList p

/-- §730. Does what the first pass has to do for `q`, a node of type `t` that is not a noad. -/
private def convertNode (q : Pointer) (t : Int32) : Proc Unit := proc do
  if t == styleNode then
    curStyle.set (← subtype q)
    setCurSize
  else if t == choiceNode then makeChoice q
  else if t == glueNode then convertGlue q
  else if t == kernNode then mathKern q (← curMu.get)
  else if !(t >= ruleNode && t <= adjustNode || t == discNode || t == whatsitNode || t == penaltyNode) then
    confusion "mlist1"

/-! ## The second pass (§760–§767) -/

/-- §762. Makes the delimiter in noad `q` large enough for a formula of the given style, depth and height. Returns the
class of the delimiter. In extended mode the spaces around it are those of that style too. -/
private def makeLeftRight (q : Pointer) (style : Int32) (maxD maxH : Scaled) : Proc Int32 := proc do
  let size := styleSize style
  if ← eTeXMode.get then
    curStyle.set style
    setCurSize
  else curSize.set size
  let below := maxD + (← axisHeight size)
  let delta1 := max (maxH + maxD - below) below
  let delta := max (delta1 / 500 * (← delimiterFactor.get)) (delta1 + delta1 - (← delimiterShortfall.get))
  setNewHlist q (← varDelimiter (delimiter q) size delta)
  return (← type q) - (leftNoad - openNoad)

/-- §764. The space between two noads, which has one row of eight digits for each class of the first and one digit in it
for each class of the second. There is no space for `0`, a thin one for `1` and `2`, a medium one for `3` and a thick
one for `4`; only `2` applies to script styles too, and `*` cannot happen. -/
private def mathSpacing : ByteArray := "0234000122*4000133**3**344*0400400*000000234000111*1111112341011".toUTF8

/-- §766. Appends the space between noads of classes `rType` and `t` to the hlist that ends at `p`, and returns its new
end. -/
private def appendSpacing (p : Pointer) (rType t : Int32) : Proc Pointer := proc do
  let digit : Int32 := ⟨(mathSpacing.get! (8 * (rType - ordNoad) + t - ordNoad).toNatClampNeg).toUInt32⟩
  if digit == '*' then confusion "mlist4"
  if digit == '0' || digit != '2' && (← curStyle.get) >= scriptStyle then return p
  let param := if digit == '3' then medMuSkip else if digit == '4' then thickMuSkip else thinMuSkip
  let y ← mathGlue (← param.get) (← curMu.get)
  let z ← newGlue y
  setGlueRefCount y null
  setLink p z
  setSubtype z (param.loc - glueBase + 1)
  return z

/-- §761. How many words the noads of type `t` have. -/
private def noadWords (t : Int32) : Int32 :=
  if t == radicalNoad then radicalNoadSize else if t == accentNoad then accentNoadSize
  else if t == fractionNoad then fractionNoadSize else noadSize

/-- §760. Joins the hlists that the first pass has made from the items of an mlist, and frees its noads. -/
private partial def joinHlists (mlist : Pointer) (style : Int32) (maxH maxD : Scaled) (penalties : Bool) :
    Proc Unit := proc do
  let p ← tempHead
  setLink p null
  curStyle.set style
  setCurSize
  append p mlist 0
where
  /-- §760, §761. Appends the items from `q` on to the hlist that ends at `p`. The class of the noad before them is
  `rType`, or 0 if there is none. -/
  append (p q : Pointer) (rType : Int32) : Proc Unit := proc do
    if q == null then return
    let type ← type q
    if type == styleNode then
      curStyle.set (← subtype q)
      setCurSize
      let next ← link q
      freeNode q styleNodeSize
      append p next rType
    else if type >= ordNoad && type <= rightNoad then
      let t ←
        if type == leftNoad || type == rightNoad then makeLeftRight q style maxD maxH
        else pure (if type >= opNoad && type <= innerNoad then type else ordNoad)
      let p ← if rType > 0 then appendSpacing p rType t else pure p
      let p ← appendHlist p (← newHlist q)
      let next ← link q
      let p ← if penalties && next != null then appendPenalty p t (← Tex.Engine.type next) else pure p
      freeNode q (noadWords type)
      append p next (if type == rightNoad then openNoad else t)
    else
      if !(type >= ruleNode && type <= adjustNode || type == discNode || type == whatsitNode
          || type >= glueNode && type <= penaltyNode) then confusion "mlist3"
      setLink p q
      let next ← link q
      setLink q null
      append q next rType
  /-- §767. Appends the hlist `q` to the one that ends at `p`, and returns its new end. -/
  appendHlist (p q : Pointer) : Proc Pointer := proc do
    if q == null then return p
    setLink p q
    lastInList q
  /-- §767. Appends the penalty for a break after a noad of class `t`, unless it is infinite or the next item, of type
  `next`, is a penalty or a relation. -/
  appendPenalty (p : Pointer) (t next : Int32) : Proc Pointer := proc do
    let pen ← if t == binNoad then binOpPenalty.get else if t == relNoad then relPenalty.get else pure infPenalty
    if pen >= infPenalty || next == penaltyNode || next == relNoad then return p
    let z ← newPenalty pen
    setLink p z
    return z

/-! ## The first pass (§720, §721, §726–§759) -/

/-- §721. Removes the italic correction that is of no use when the box `x` holds just one character. -/
private def simplifyTrivialBox (x : Pointer) : Proc Unit := proc do
  let q ← listPtr x
  if ← isCharNode q then
    let r ← link q
    if r != null then
      if (← link r) == null && !(← isCharNode r) then
        if (← type r) == kernNode then
          freeNode r smallNodeSize
          setLink q null

/-- §736. Centers the nucleus of the `\vcenter` noad `q` on the axis. -/
private def makeVcenter (q : Pointer) : Proc Unit := proc do
  let v ← info (nucleus q)
  if (← type v) != vlistNode then confusion "vcenter"
  let delta := (← height v) + (← depth v)
  setHeight v ((← axisHeight (← curSize.get)) + half delta)
  setDepth v (delta - (← height v))

/-- The font and the glyph of the first character of the script in field `a`, if the font is one for mathematics. XeTeX looks for
it behind spaces, and in the part of a `\mathchoice` that counts. -/
private partial def firstGlyph? (a : Pointer) : TexM (Option (Int32 × Int32)) := do
  if !(← isXeTeX.get) then return none
  let kind ← mathType a
  let style := subStyle (← curStyle.get)
  if kind == mathChar then glyphIn a style
  else if kind == subMlist then search (← info a) style
  else return none
where
  search (p : Pointer) (style : Int32) : TexM (Option (Int32 × Int32)) := do
    if p == null then return none
    let t ← type p
    if t == kernNode || t == glueNode then search (← link p) style
    else if t == styleNode then search (← link p) (← subtype p)
    else if t == choiceNode then
      let list ← if style < textStyle then displayMlist p else if style < scriptStyle then textMlist p
        else if style < scriptScriptStyle then scriptMlist p else scriptScriptMlist p
      search list style
    else if t >= ordNoad && t <= punctNoad then glyphIn (nucleus p) style
    else return none
  glyphIn (a : Pointer) (style : Int32) : TexM (Option (Int32 × Int32)) := do
    if (← mathType a) != mathChar then return none
    let outer ← curStyle.get
    let outerFont ← curF.get
    curStyle.set style
    setCurSize
    fetch a
    let f ← curF.get
    let glyph? ← if ← isMathFont f then do pure (some (f, ← glyphByItself f (← curC.get))) else pure none
    curF.set outerFont
    curStyle.set outer
    setCurSize
    return glyph?

mutual

/-- §726. Turns the mlist at `curMlist` into an hlist, and leaves that after `tempHead`. -/
partial def mlistToHlist : Proc Unit := proc do
  let mlist ← curMlist.get
  let penalties ← mlistPenalties.get
  let style ← curStyle.get
  setCurSize
  let (maxH, maxD) ← translateItems style mlist null opNoad 0 0
  joinHlists mlist style maxH maxD penalties

/-- §720, §754. The hlist for the mlist `p` in style `s`, without penalties. -/
private partial def subsidiaryHlist (p : Pointer) (s : Int32) : Proc Pointer := proc do
  let saveStyle ← curStyle.get
  curMlist.set p
  curStyle.set s
  mlistPenalties.set false
  mlistToHlist
  curStyle.set saveStyle
  setCurSize
  link (← tempHead)

/-- §720. A box, not shifted, with what field `p` holds in style `s`. -/
partial def cleanBox (p : Pointer) (s : Int32) : Proc Pointer := proc do
  let kind ← mathType p
  let q ←
    if kind == mathChar then do
      let noad ← newNoad
      copyCharacter (nucleus noad) p
      subsidiaryHlist noad s
    else if kind == subBox then info p
    else if kind == subMlist then subsidiaryHlist (← info p) s
    else newNullBox
  let isClean ←
    if q == null || (← isCharNode q) then pure false
    else pure ((← link q) == null && (← type q) <= vlistNode && (← shiftAmount q) == 0)
  let x ← if isClean then pure q else hpack q 0 additional
  simplifyTrivialBox x
  return x

/-- §726–§729. Translates the items from `q` on, in an mlist that starts in the given style. The noad before them is
`r`, of type `rType`. Returns the height and depth of all items, where `maxH` and `maxD` are those of the ones before
`q`. A `\middle` goes back to the style at the start. -/
private partial def translateItems (style : Int32) (q r : Pointer) (rType : Int32) (maxH maxD : Scaled) :
    TexM (Scaled × Scaled) := do
  if q == null then
    if rType == binNoad then setType r ordNoad
    return (maxH, maxD)
  let t ← type q
  if t < ordNoad then
    convertNode q t
    let (maxH, maxD) ← if t == ruleNode then pure (max maxH (← height q), max maxD (← depth q)) else pure (maxH, maxD)
    translateItems style (← link q) r rType maxH maxD
  else if t == binNoad && (rType >= opNoad && rType <= openNoad || rType == punctNoad || rType == leftNoad) then
    setType q ordNoad
    translateItems style q r rType maxH maxD
  else
    if rType == binNoad && (t == relNoad || t == closeNoad || t == punctNoad || t == rightNoad) then setType r ordNoad
    if t == leftNoad then translateItems style (← link q) q t maxH maxD
    else if t == rightNoad then
      curStyle.set style
      setCurSize
      translateItems style (← link q) q leftNoad maxH maxD
    else
      translateNoad q t
      let z ← hpack (← newHlist q) 0 additional
      let maxH := max maxH (← height z)
      let maxD := max maxD (← depth z)
      freeNode z boxNodeSize
      translateItems style (← link q) q t maxH maxD

/-- §728, §733. Translates the noad `q`, of type `t`, into `newHlist q`. -/
private partial def translateNoad (q : Pointer) (t : Int32) : Proc Unit := proc do
  if t == fractionNoad then makeFraction q
  else if t == opNoad then
    let delta ← makeOp q
    if (← subtype q) != limits then translateFields q delta
  else
    if t == ordNoad then makeOrd q
    else if t == radicalNoad then makeRadical q
    else if t == overNoad then makeOver q
    else if t == underNoad then makeUnder q
    else if t == accentNoad then makeMathAccent q
    else if t == vcenterNoad then makeVcenter q
    else if t > innerNoad then confusion "mlist1"
    translateFields q 0

/-- §754. Translates the nucleus of noad `q` and attaches its scripts, the superscript `delta` to the right of the
subscript. -/
private partial def translateFields (q : Pointer) (delta : Scaled) : Proc Unit := proc do
  let kind ← mathType (nucleus q)
  let delta ←
    if kind == mathChar || kind == mathTextChar then makeCharacter q
    else do
      let p ←
        if kind == empty then pure null
        else if kind == subBox then info (nucleus q)
        else do
          if kind != subMlist then confusion "mlist2"
          hpack (← subsidiaryHlist (← info (nucleus q)) (← curStyle.get)) 0 additional
      setNewHlist q p
      pure delta
  if (← mathType (subscr q)) != empty || (← mathType (supscr q)) != empty then makeScripts q delta

/-- §734. Puts a line over the nucleus of noad `q`. -/
private partial def makeOver (q : Pointer) : Proc Unit := proc do
  let x ← cleanBox (nucleus q) (crampedStyle (← curStyle.get))
  let t ← defaultRuleThickness
  setField (nucleus q) subBox (← overbar x (3 * t) t)

/-- §735. Puts a line under the nucleus of noad `q`. -/
private partial def makeUnder (q : Pointer) : Proc Unit := proc do
  let x ← cleanBox (nucleus q) (← curStyle.get)
  let t ← defaultRuleThickness
  let p ← newKern (3 * t)
  setLink x p
  setLink p (← fractionRule t)
  let y ← vpack x 0 additional
  let delta := (← height y) + (← depth y) + t
  setHeight y (← height x)
  setDepth y (delta - (← height y))
  setField (nucleus q) subBox y

/-- §737. Puts a radical sign and a line around the nucleus of noad `q`. An OpenType font can have the sign lower than where
the line is, so its box is moved up to there. -/
private partial def makeRadical (q : Pointer) : Proc Unit := proc do
  let style ← curStyle.get
  let size ← curSize.get
  let f ← famFnt (mathFamily (← smallVariant (leftDelimiter q)) + size)
  let isMathFont ← isMathFont f
  let t ← if isMathFont then mathConstant f .radicalRuleThickness else defaultRuleThickness
  let x ← cleanBox (nucleus q) (crampedStyle style)
  let clr ← if isMathFont then mathConstant f (if style < textStyle then .radicalDisplayStyleVerticalGap else .radicalVerticalGap)
    else pure (t + abs (← if style < textStyle then mathXHeight size else pure t) / 4)
  let total := (← height x) + (← depth x)
  let y ← varDelimiter (leftDelimiter q) size (total + clr + t)
  if isMathFont then
    setDepth y ((← height y) + (← depth y) - t)
    setHeight y t
  let delta := (← depth y) - (total + clr)
  let clr := if delta > 0 then clr + half delta else clr
  setShiftAmount y (-((← height x) + clr))
  setLink y (← overbar x clr (← height y))
  setField (nucleus q) subBox (← hpack y 0 additional)

/-- §738, §739. Puts the accent of noad `q` over its nucleus, or under it for XeTeX's `bottomAccent`. -/
private partial def makeMathAccent (q : Pointer) : Proc Unit := proc do
  fetch (accentChr q)
  let i ← curI.get
  let f ← curF.get
  let c ← curC.get
  let isOpenType ← isOpenType f
  if !isOpenType && !charExists i then return
  let isBelow := (← subtype q) >= bottomAccent
  let s ← if isOpenType then pure 0 else skew (nucleus q)
  let place? ← if isOpenType && !isBelow then accentPlace? q else pure none
  let x ← cleanBox (nucleus q) (crampedStyle (← curStyle.get))
  let w ← width x
  let h ← height x
  let base ← if ← isMathFont f then mathConstant f .accentBaseHeight else xHeight f
  let hasScripts := (← mathType (supscr q)) != empty || (← mathType (subscr q)) != empty
  let x ← if hasScripts && (← mathType (nucleus q)) == mathChar then boxWithScripts q x else pure x
  let delta := min h base + (← height x) - h
  let h ← height x
  let y ←
    if isOpenType then do
      let (y, place) ← accentBox q f c w
      setShiftAmount y (place?.getD (half w) - place)
      pure y
    else do
      let y ← charBox f (← largestAccent f c i w) (accentChr q)
      setShiftAmount y (s + half (w - (← width y)))
      pure y
  setWidth y 0
  let y ←
    if isBelow then do
      setLink x y
      let y ← vpack x 0 additional
      setShiftAmount y ((← height y) - h)
      pure y
    else do
      let p ← newKern (-delta)
      setLink p x
      setLink y p
      let y ← vpack y 0 additional
      if (← height y) < h then
        let p ← newKern (h - (← height y))
        setLink p (← listPtr y)
        setListPtr y p
        setHeight y h
      pure y
  setWidth y (← width x)
  setField (nucleus q) subBox y

/-- §742. Moves the scripts of the accent noad `q` into its nucleus, and returns a box with that instead of the box `x`,
which did not have them. -/
private partial def boxWithScripts (q x : Pointer) : Proc Pointer := proc do
  flushNodeList x
  let x ← newNoad
  copyCharacter (nucleus x) (nucleus q)
  copyCharacter (supscr x) (supscr q)
  copyCharacter (subscr x) (subscr q)
  setField (supscr q) empty null
  setField (subscr q) empty null
  setField (nucleus q) subMlist x
  cleanBox (nucleus q) (← curStyle.get)

/-- §743, §744. Translates the fraction noad `q`. -/
private partial def makeFraction (q : Pointer) : Proc Unit := proc do
  if (← thickness q) == defaultCode then setThickness q (← defaultRuleThickness)
  let style ← curStyle.get
  let x ← cleanBox (numerator q) (numStyle style)
  let z ← cleanBox (denominator q) (denomStyle style)
  if (← width x) < (← width z) then finishFraction q (← rebox x (← width z)) z
  else finishFraction q x (← rebox z (← width x))

/-- §749. Prepares the nucleus of the operator noad `q`, and translates the noad if its limits go above and below.
Returns how far a superscript goes to the right of a subscript. -/
private partial def makeOp (q : Pointer) : Proc Scaled := proc do
  let style ← curStyle.get
  if (← subtype q) == normal && style < textStyle then setSubtype q limits
  let delta ← if (← mathType (nucleus q)) == mathChar then makeOperator q else pure 0
  let f ← curF.get
  if (← subtype q) == limits then
    let x ← cleanBox (supscr q) (supStyle style)
    let y ← cleanBox (nucleus q) style
    let z ← cleanBox (subscr q) (subStyle style)
    curF.set f
    attachLimits q x y z delta
  return delta

/-- §749. Puts the character that is the nucleus of the operator noad `q` into a box centered on the axis, using a
larger variant in display style. Returns its italic correction. -/
private partial def makeOperator (q : Pointer) : Proc Scaled := proc do
  let style ← curStyle.get
  fetch (nucleus q)
  let f ← curF.get
  let i ← curI.get
  if style < textStyle && charTag i == listTag then
    let c := remByte i
    let i ← charInfo f c
    if charExists i then
      curC.set c
      curI.set i
      setChrIn (nucleus q) c
  let delta ← if ← isOpenType f then pure 0 else charItalic f (← curI.get)
  let x ← cleanBox (nucleus q) style
  let delta ← if ← isMathFont f then growOperator x (style < textStyle) (nucleus q) else pure delta
  if (← mathType (subscr q)) != empty && (← subtype q) != limits then setWidth x ((← width x) - delta)
  setShiftAmount x (half ((← height x) - (← depth x)) - (← axisHeight (← curSize.get)))
  setField (nucleus q) subBox x
  return delta

/-- §756. Attaches the scripts of noad `q` to `newHlist q`, the superscript `delta` to the right of the subscript. -/
private partial def makeScripts (q : Pointer) (delta : Scaled) : Proc Unit := proc do
  let style ← curStyle.get
  let f ← curF.get
  let (shiftUp, shiftDown) ← scriptShifts (← newHlist q)
  let x ←
    if (← mathType (supscr q)) == empty then do
      let first? ← firstGlyph? (subscr q)
      let x ← cleanBox (subscr q) (subStyle style)
      curF.set f
      discard (kernScript q first? false (← finishSubscript x shiftDown))
      pure x
    else do
      let first? ← firstGlyph? (supscr q)
      let x ← cleanBox (supscr q) (supStyle style)
      curF.set f
      let shiftUp ← finishSuperscript x shiftUp
      if (← mathType (subscr q)) == empty then
        discard (kernScript q first? true shiftUp)
        setShiftAmount x (-shiftUp)
        pure x
      else
        let first? ← firstGlyph? (subscr q)
        let y ← cleanBox (subscr q) (subStyle style)
        curF.set f
        let (shiftUp, shiftDown) ← separateScripts x y shiftUp shiftDown
        let kern ← kernScript q first? false shiftDown
        stackScripts x y (delta - kern) shiftUp shiftDown
  let p ← newHlist q
  if p == null then setNewHlist q x else setLink (← lastInList p) x

end

end Tex.Engine

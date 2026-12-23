import Tex.XeTeX.Items

/-!
# XeTeX's commands that turn something into characters
-/

namespace Tex.Engine

private def insertOne (t : Int32) : Proc Unit := proc do
  let p ← getAvail
  setInfo p t
  insList p

/-- Reads the category for `\Ucharcat`. -/
private def scanCategory : Proc Int32 := proc do
  scanInt
  let cat ← curVal.get
  if cat >= leftBraceCmd && cat <= activeCharCmd && cat != outParamCmd && cat != ignoreCmd then return cat
  printErr "Invalid code ("
  printInt cat
  print "), should be in the ranges 1..4, 6..8, 10..13"
  help #["I'm going to use 12 instead of that illegal code value."]
  error
  return otherCharCmd

/-- §470. Carries out one of XeTeX's commands that turn something into characters. -/
def convertWide : Proc Unit := proc do
  let c ← curChr.get
  if c == xeTeXRevisionCode then
    discard <| printedToks (print ".999998")
    insList (← link (← tempHead))
  else if c == xeTeXUcharCode then
    scanUsvNum
    let chr ← curVal.get
    insertOne (if chr == ' ' then spaceToken else otherToken + chr)
  else if c == xeTeXUcharcatCode then
    scanUsvNum
    let chr ← curVal.get
    let cat ← scanCategory
    insertOne (if cat == activeCharCmd then csTokenFlag + activeBase + chr else charLimit * cat + chr)
  else
    scanFontIdent
    let f ← curVal.get
    if c == xeTeXGlyphNameCode then
      if let some { font, .. } ← openedFont? f then
        scanInt
        let glyph ← curVal.get
        discard <| printedToks (print (font.face.glyphNames.get.getD glyph.toUInt32.toNat ""))
        return ← insList (← link (← tempHead))
    reportUnsuitableFont convertCmd c f <|
      if c == xeTeXGlyphNameCode then "a native platform font"
      else if c == xeTeXVariationNameCode then "an AAT font" else "an AAT or Graphite font"
    insList null

end Tex.Engine

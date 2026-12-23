import Tex.Engine.Primitives
import Tex.XeTeX.Words

/-!
# Displaying token lists, boxes and equivalents

Nothing here allocates memory, so running out of it can still be reported.
-/

namespace Tex.Engine

/-! ## Token lists (§292–§299) -/

/-- §316. Notes that the second line of an error's context starts here. -/
def setTrickCount : Proc Unit := proc do
  let printed ← tally.get
  let errorLine ← config (·.errorLine)
  firstCount.set printed
  trickCount.set (max (printed + 1 + errorLine - (← config (·.halfErrorLine))) errorLine)

/-- Notes where the token at `p` was read, which comes next in a file or in the string pool. -/
private def noteOrigin (p : Pointer) : Proc Unit := proc do
  let env ← env
  let setting ← selector.get
  let position := (← poolPtr.get).toNatClampNeg
  let place ← places.get p
  if setting < noPrint then
    env.writeFile.modify (·.modify setting.toNatClampNeg fun file =>
      { file with origins := file.origins.note file.bytes.size place })
  else if setting == newString then env.stringOrigins.modify (·.note position place)

/-- §292. Prints the token list at `p` until `l` characters have been printed, noting when it gets to `q`. -/
partial def showTokenList (p q : Pointer) (l : Int32) : Proc Unit := proc do
  tally.set 0
  go p '#' '0'
where
  /-- `matchChr` is the character of the last parameter, and `n` its number as a digit. -/
  go (p : Pointer) (matchChr n : Int32) : Proc Unit := proc do
    if p == null then return
    if (← tally.get) >= l then return ← printEsc "ETC."
    if p == q then setTrickCount
    if p < (← hiMemMin.get) || p > (← memEnd.get) then return ← printEsc "CLOBBERED."
    if ← keepsOrigins.get then noteOrigin p
    let t ← info p
    let rest ← link p
    if t >= csTokenFlag then
      printCs (t - csTokenFlag)
      go rest matchChr n
    else if t < 0 then
      printEsc "BAD."
      go rest matchChr n
    else
      let m := tokenCmd t
      let c := tokenChr t
      if m == macParamCmd then
        printCharacter c
        printCharacter c
        go rest matchChr n
      else if m == outParamCmd then
        printCharacter matchChr
        if c > 9 then return ← printChar '!'
        printChar (c + '0')
        go rest matchChr n
      else if m == matchCmd then
        printCharacter c
        printChar (n + 1)
        if n + 1 > '9' then return
        go rest c (n + 1)
      else if m == endMatchCmd then
        if c == 0 then print "->"
        go rest matchChr n
      else
        if m == relaxCmd || m == endvCmd || m > otherCharCmd then printEsc "BAD." else printCharacter c
        go rest matchChr n

/-- §295. Prints a token list that has a reference count. -/
def tokenShow (p : Pointer) : Proc Unit := proc do
  if p != null then showTokenList (← link p) null 10000000

/-- §296. Prints what the current token means. -/
def printMeaning : Proc Unit := proc do
  let cmd ← curCmd.get
  let chr ← curChr.get
  printCmdChr cmd chr
  if cmd >= callCmd || cmd == topBotMarkCmd && chr < marksCode then
    printChar ':'
    printLn
    tokenShow (← if cmd >= callCmd then pure chr else curMark.get chr)

/-- §306. Shows what was being read when something ran away. -/
def runaway : Proc Unit := proc do
  let status ← scannerStatus.get
  if status > skipping then
    printNl "Runaway "
    let list ← if status == defining then do print "definition"; defRef.get
      else if status == matching then do print "argument"; tempHead
      else if status == aligning then do print "preamble"; holdHead
      else do print "text"; defRef.get
    printChar '?'
    printLn
    showTokenList (← link list) null ((← config (·.errorLine)) - 10)

/-- §211 -/
def printMode (m : Int32) : Proc Unit := proc do
  if m == 0 then print "no"
  else
    let kind := abs m / (maxCommand + 1)
    print <|
      if m > 0 then if kind == 0 then "vertical" else if kind == 1 then "horizontal" else "display math"
      else if kind == 0 then "internal vertical" else if kind == 1 then "restricted horizontal" else "math"
  print " mode"

/-- §299. Prints where a conditional started, if that is known. -/
def printIfLine (l : Int32) : Proc Unit := proc do
  if l != 0 then
    print " entered on line "
    printInt l

/-- §299. Prints how deep the conditional is that the current command belongs to, and where it started. -/
private def printIfLevel : Proc Unit := proc do
  let isTest := (← curCmd.get) == ifTestCmd
  print ": "
  if !isTest then
    printCmdChr ifTestCmd (← curIf.get)
    printChar ' '
  let mut n := if isTest then 1 else 0
  let mut p ← condPtr.get
  while p != null do
    n := n + 1
    p := ← link p
  print "(level "
  printInt n
  printChar ')'
  printIfLine (← if isTest then line.get else ifLine.get)

/-- §299. Traces the command TeX is about to carry out. -/
def showCurCmdChr : Proc Unit := proc do
  beginDiagnostic
  printNl "{"
  let m ← mode.get
  if m != (← shownMode.get) then
    printMode m
    print ": "
    shownMode.set m
  printCmdChr (← curCmd.get) (← curChr.get)
  if (← tracingIfs.get) > 0 && ((← curCmd.get) == ifTestCmd || (← curCmd.get) == fiOrElseCmd) then printIfLevel
  printChar '}'
  endDiagnostic false

/-! ## Highlights of a list (§174–§178) -/

/-- Prints the name that macros gave a font, and how much wider its characters are than those of the font that they come
from. `\pdftracingfonts` adds the name of the font's file, and its size if it is not the usual one. -/
private def printFontId (f : Int32) : Proc Unit := proc do
  if f < nullFont || f > (← config (·.fontMax)) then printChar '*'
  else
    let original ← originalFont.get f
    printEscStr (← fontIdText (if original == nullFont then f else original))
    if (← pdfTracingFonts.get) > 0 then
      print " ("
      slowPrint (← fontName.get f)
      if (← fontSize.get f) != (← fontDsize.get f) then
        printChar '@'
        printScaled (← fontSize.get f)
        print "pt"
      printChar ')'
    else if original != nullFont then
      let change ← expansion.get f
      print (if change > 0 then " (+" else " (")
      printInt change
      printChar ')'

/-- Prints the text of the word at `p`. -/
private def printWord (p : Pointer) : Proc Unit := proc do
  for char in (← wordAt p).text do printCharacter ⟨char⟩

/-- §174. Prints the highlights of a list, for reports on overfull and underfull boxes. -/
partial def shortDisplay (p : Pointer) : Proc Unit := proc do
  if p <= memMin then return
  let mut p := p
  if ← isCharNode p then
    if p <= (← memEnd.get) then
      let f ← font p
      if f != (← fontInShortDisplay.get) then
        printFontId f
        printChar ' '
        fontInShortDisplay.set f
      printCharacter (← character p)
  else
    let t ← type p
    if t == ruleNode then printChar '|'
    else if t == glueNode then
      if (← gluePtr p) != zeroGlue then printChar ' '
    else if t == mathNode then
      if (← subtype p) >= lCode then print "[]" else printChar '$'
    else if t == ligatureNode then shortDisplay (← ligPtr p)
    else if t == discNode then
      shortDisplay (← preBreak p)
      shortDisplay (← postBreak p)
      for _ in upTo 1 (← replaceCount p) do
        if (← link p) != null then p := ← link p
    else if ← isWord p then
      let f ← wordFont p
      if f != (← fontInShortDisplay.get) then
        printEscStr (← fontIdText f)
        printChar ' '
        fontInShortDisplay.set f
      printWord p
    else if t <= adjustNode || t == whatsitNode || t == unsetNode then print "[]"
  shortDisplay (← link p)

/-- §176 -/
def printFontAndChar (p : Pointer) : Proc Unit := proc do
  if p > (← memEnd.get) then printEsc "CLOBBERED."
  else
    printFontId (← font p)
    printChar ' '
    printCharacter (← character p)

/-- §176. Prints a token list in braces. -/
def printMark (p : Pointer) : Proc Unit := proc do
  printChar '{'
  if p < (← hiMemMin.get) || p > (← memEnd.get) then printEsc "CLOBBERED."
  else showTokenList (← link p) null ((← config (·.maxPrintLine)) - 10)
  printChar '}'

/-- §176 -/
def printRuleDimen (d : Scaled) : Proc Unit := if isRunning d then printChar '*' else printScaled d

/-- §177. Prints a component of glue whose finite units are `unit`. -/
def printGlue (d : Scaled) (order : Int32) (unit : String) : Proc Unit := proc do
  printScaled d
  if order < normal || order > filll then print "foul"
  else if order > normal then
    print "fil"
    for _ in upTo 2 order do printChar 'l'
  else print unit

/-- §178. Prints a glue specification. -/
def printSpec (p : Pointer) (unit : String) : Proc Unit := proc do
  if p < memMin || p >= (← loMemMax.get) then printChar '*'
  else
    printScaled (← width p)
    print unit
    if (← stretch p) != 0 then
      print " plus "
      printGlue (← stretch p) (← stretchOrder p) unit
    if (← shrink p) != 0 then
      print " minus "
      printGlue (← shrink p) (← shrinkOrder p) unit

/-- §225. Prints the name of glue parameter number `n`. -/
def printSkipParam (n : Int32) : Proc Unit := proc do
  let isMu := glueBase + n >= thinMuSkip.loc && glueBase + n < xeTeXGlueBase
  let name? ← primitiveName? (if isMu then assignMuGlueCmd else assignGlueCmd) (glueBase + n)
  if let some name := name? then printEsc name else print "[unknown glue parameter!]"

/-! ## Lists in full (§179–§198, §690–§697, §1355, §1356) -/

/-- §694 -/
private def printStyle (c : Int32) : Proc Unit := proc do
  if let some name ← primitiveName? mathStyleCmd (c / 2 * 2) then printEsc name else print "Unknown style!"

/-- §691 -/
private def printFamAndChar (p : Pointer) : Proc Unit := proc do
  let code ← left p
  printEsc "fam"
  printInt (mathFamily code)
  printChar ' '
  printCharacter (mathChr code)

/-- §691. Prints a delimiter field as a 24-bit number. -/
private def printDelimiter (p : Pointer) : Proc Unit := proc do
  let a := mathNumber (← left p) * 0x1000 + mathNumber (← right p)
  if a < 0 then printInt a else printHex a

/-- §186. Prints how far the glue in a box was stretched or shrunk. -/
private def printGlueSet (p : Pointer) : Proc Unit := proc do
  let g ← glueSet p
  if g != 0.0 && (← glueSign p) != normal then
    print ", glue set "
    if (← glueSign p) == shrinking then print "- "
    if g.abs > 20000.0 then
      print (if g > 0.0 then ">" else "< -")
      printGlue (20000 * unity) (← glueOrder p) ""
    else printGlue (round (65536.0 * g)) (← glueOrder p) ""

/-- §1355 -/
private def printWriteWhatsit (name : String) (p : Pointer) : Proc Unit := proc do
  printEsc name
  let stream ← info (p + 1)
  if stream < 16 then printInt stream
  else printChar (if stream == 16 then '*' else '-')

/-! ## pdfTeX's whatsits -/

/-- Prints a token list in braces after `label`, unless it is null. -/
private def printText (label : String) (p : Pointer) : Proc Unit := proc do
  if p != null then
    print label
    printMark p

/-- Prints the size of something that takes up room, if it is given. -/
private def printSize (p : Pointer) : Proc Unit := proc do
  printChar '('
  printRuleDimen (← height p)
  printChar '+'
  printRuleDimen (← depth p)
  print ")x"
  printRuleDimen (← width p)

/-- Prints the name or number of a destination. -/
private def printId (isName : Bool) (id : Int32) : Proc Unit := proc do
  if isName then printText " name" id
  else
    print " num"
    printInt id

private def printAction (p : Pointer) : Proc Unit := proc do
  print " action"
  let kind ← actionKind p
  if kind == actionUser then printText " user" (← actionText p)
  else
    printText " file" (← actionFile p)
    if kind == actionPage then
      print " page"
      printInt (← actionId p)
      printMark (← actionText p)
    else
      print (if kind == actionThread then " thread" else " goto")
      printId ((← actionIsName p) == 1) (← actionId p)

/-- Displays a whatsit that one of pdfTeX's primitives made. -/
private def displayPdfWhatsit (p : Pointer) (kind : Int32) : Proc Unit := proc do
  let some name ← primitiveName? extensionCmd kind | print "whatsit?"
  printEsc name
  if kind == pdfLiteralNode then
    let mode ← literalMode p
    if mode >= lateLiteral then print " shipout"
    let mode := mode % lateLiteral
    if mode == literalPage then print " page" else if mode == literalDirect then print " direct"
    printMark (← pdfText p)
  else if kind == pdfSetmatrixNode then printMark (← pdfText p)
  else if kind == pdfColorstackNode then
    let action ← colorAction p
    printChar ' '
    printInt (action / 4)
    print (#[" set", " push", " pop", " current"].getD (action % 4).toNatClampNeg "")
    printText " " (← pdfText p)
  else if hasSize kind then printSize p
  else if kind == pdfAnnotNode then
    printSize p
    printMark (← pdfAttributes p)
  else if kind == pdfStartLinkNode then
    printSize p
    printText " attr" (← pdfAttributes p)
    printAction (← linkAction p)
  else if kind == pdfDestNode then
    if (← destElement p) != 0 then
      print " struct"
      printInt (← destElement p)
    printId ((← idIsName p) == 1) (← pdfId p)
    let view ← destKind p
    print (#[" xyz", " fit", " fith", " fitv", " fitr", " fitb", " fitbh", " fitbv"].getD view.toNatClampNeg "")
    if view == destXyz && (← destZoom p) != null then
      print " zoom"
      printInt (← destZoom p)
    if view == destFitR then printSize p
  else if kind == pdfThreadNode || kind == pdfStartThreadNode then
    printSize p
    printText " attr" (← pdfAttributes p)
    printId ((← idIsName p) == 1) (← pdfId p)

/-- Displays one of XeTeX's whatsits. -/
private def displayXeTeXWhatsit (p : Pointer) (kind : Int32) : Proc Unit := proc do
  if kind == pictureNode || kind == pdfPageNode then
    printEsc (if kind == pictureNode then "XeTeXpicfile" else "XeTeXpdffile")
    print " \""
    printStr (← picturePath p)
    return ← printChar '"'
  printEscStr (← fontIdText (← wordFont p))
  if kind == wordNode then
    printChar ' '
    printWord p
  else
    print " glyph#"
    printInt (← glyphNumber p)

mutual

/-- §182. Displays a list, one line to a node, each line starting with the string being built. -/
partial def showNodeList (p : Pointer) : Proc Unit := proc do
  if (← curLength) > (← depthThreshold.get) then
    if p > null then print " []"
  else go p 1
where
  go (p : Pointer) (n : Int32) : Proc Unit := proc do
    if p <= memMin then return
    printLn
    printCurrentString
    if p > (← memEnd.get) then return ← print "Bad link, display aborted."
    if n > (← breadthMax.get) then return ← print "etc."
    displayNode p
    go (← link p) (n + 1)

/-- §180. Displays a list one level deeper, with `mark` at the start of each line. -/
partial def displaySublist (mark : Char) (p : Pointer) : Proc Unit := proc do
  appendChar mark
  showNodeList p
  flushChar

/-- §183 -/
partial def displayNode (p : Pointer) : Proc Unit := proc do
  if ← isCharNode p then return ← printFontAndChar p
  let t ← type p
  if t == hlistNode || t == vlistNode || t == unsetNode then displayBox p t
  else if t == ruleNode then
    printEsc "rule("
    printRuleDimen (← height p)
    printChar '+'
    printRuleDimen (← depth p)
    print ")x"
    printRuleDimen (← width p)
  else if t == insNode then
    printEsc "insert"
    printInt (← subtype p)
    print ", natural size "
    printScaled (← height p)
    print "; split("
    printSpec (← splitTopPtr p) ""
    printChar ','
    printScaled (← depth p)
    print "); float cost "
    printInt (← floatCost p)
    displaySublist '.' (← insPtr p)
  else if t == whatsitNode then displayWhatsit p
  else if t == glueNode then displayGlue p
  else if t == kernNode then
    let kind ← subtype p
    printEsc (if kind == muGlue then "mkern" else "kern")
    if kind != normal && kind != muGlue then printChar ' '
    printScaled (← width p)
    if kind == accKern then print " (for accent)"
    if kind == characterKern then print " (for \\pdfprependkern/\\pdfappendkern)"
    if kind == spaceAdjustment then print " (space adjustment)"
    if kind == muGlue then print "mu"
  else if t == marginKernNode then
    printEsc "kern"
    printScaled (← width p)
    print (if (← subtype p) == leftSide then " (left margin)" else " (right margin)")
  else if t == mathNode then
    let kind ← subtype p
    if kind > after then
      printEsc (if odd kind then "end" else "begin")
      printChar (if kind > rCode then 'R' else if kind > lCode then 'L' else 'M')
    else
      printEsc "math"
      print (if kind == before then "on" else "off")
      if (← width p) != 0 then
        print ", surrounded "
        printScaled (← width p)
  else if t == ligatureNode then
    let kind ← subtype p
    printFontAndChar (ligChar p)
    print " (ligature "
    if kind > 1 then printChar '|'
    fontInShortDisplay.set (← font (ligChar p))
    shortDisplay (← ligPtr p)
    if odd kind then printChar '|'
    printChar ')'
  else if t == penaltyNode then
    printEsc "penalty "
    printInt (← penalty p)
  else if t == discNode then
    printEsc "discretionary"
    if (← replaceCount p) > 0 then
      print " replacing "
      printInt (← replaceCount p)
    displaySublist '.' (← preBreak p)
    displaySublist '|' (← postBreak p)
  else if t == markNode then
    printEsc "mark"
    if (← markClass p) != 0 then
      printChar 's'
      printInt (← markClass p)
    printMark (← markPtr p)
  else if t == adjustNode then
    printEsc "vadjust"
    if (← subtype p) != 0 then print " pre "
    displaySublist '.' (← adjustPtr p)
  else if t == styleNode then printStyle (← subtype p)
  else if t == choiceNode then
    printEsc "mathchoice"
    displaySublist 'D' (← left (p + 1))
    displaySublist 'T' (← right (p + 1))
    displaySublist 'S' (← left (p + 2))
    displaySublist 's' (← right (p + 2))
  else if t == fractionNoad then displayFraction p
  else if t >= ordNoad && t <= rightNoad then displayNoad p t
  else print "Unknown node type!"

/-- §184, §185 -/
partial def displayBox (p t : Int32) : Proc Unit := proc do
  printEsc (if t == hlistNode then "h" else if t == vlistNode then "v" else "unset")
  print "box("
  printScaled (← height p)
  printChar '+'
  printScaled (← depth p)
  print ")x"
  printScaled (← width p)
  if t == unsetNode then
    if (← spanCount p) != 0 then
      print " ("
      printInt ((← spanCount p) + 1)
      print " columns)"
    if (← glueStretch p) != 0 then
      print ", stretch "
      printGlue (← glueStretch p) (← glueOrder p) ""
    if (← glueShrink p) != 0 then
      print ", shrink "
      printGlue (← glueShrink p) (← glueSign p) ""
  else
    printGlueSet p
    if (← shiftAmount p) != 0 then
      print ", shifted "
      printScaled (← shiftAmount p)
    if (← eTeXMode.get) && t == hlistNode && (← subtype p) == dlist then print ", display"
  displaySublist '.' (← listPtr p)

/-- §189, §190 -/
partial def displayGlue (p : Pointer) : Proc Unit := proc do
  let kind ← subtype p
  if kind >= aLeaders then
    printEsc (if kind == cLeaders then "c" else if kind == xLeaders then "x" else "")
    print "leaders "
    printSpec (← gluePtr p) ""
    displaySublist '.' (← leaderPtr p)
  else
    printEsc "glue"
    if kind != normal then
      printChar '('
      if kind < condMathGlue then printSkipParam (kind - 1)
      else if kind == condMathGlue then printEsc "nonscript"
      else printEsc "mskip"
      printChar ')'
    if kind != condMathGlue then
      printChar ' '
      printSpec (← gluePtr p) (if kind < condMathGlue then "" else "mu")

/-- §1356 -/
partial def displayWhatsit (p : Pointer) : Proc Unit := proc do
  let kind ← subtype p
  if kind == openNode then
    printWriteWhatsit "openout" p
    printChar '='
    printFileName (← right (p + 1)) (← left (p + 2)) (← right (p + 2))
  else if kind == writeNode then
    printWriteWhatsit "write" p
    printMark (← right (p + 1))
  else if kind == closeNode then printWriteWhatsit "closeout" p
  else if kind == specialNode then
    printEsc "special"
    if (← left (p + 1)) != null then print " shipout"
    printMark (← right (p + 1))
  else if kind == languageNode then
    printEsc "setlanguage"
    printInt (← right (p + 1))
    print " (hyphenmin "
    printInt (← type (p + 1))
    printChar ','
    printInt (← subtype (p + 1))
    printChar ')'
  else if kind > parTokenNameCode then displayXeTeXWhatsit p kind
  else displayPdfWhatsit p kind

/-- §696 -/
partial def displayNoad (p t : Int32) : Proc Unit := proc do
  if let some name ← primitiveName? mathCompCmd t then printEsc name
  else if t == vcenterNoad then printEsc "vcenter"
  else if t == radicalNoad then
    printEsc "radical"
    printDelimiter (p + 4)
  else if t == accentNoad then
    printEsc "accent"
    printFamAndChar (p + 4)
  else
    let isMiddle := (← subtype p) == middleNoad
    printEsc (if t == leftNoad then "left" else if isMiddle then "middle" else "right")
    printDelimiter (p + 1)
  if t < leftNoad then
    let kind ← subtype p
    if kind != normal then printEsc (if kind == limits then "limits" else "nolimits")
    printSubsidiaryData (p + 1) '.'
  printSubsidiaryData (p + 2) '^'
  printSubsidiaryData (p + 3) '_'

/-- §697 -/
partial def displayFraction (p : Pointer) : Proc Unit := proc do
  printEsc "fraction, thickness "
  if (← width p) == defaultCode then print "= default" else printScaled (← width p)
  if (← left (p + 4)) != 0 || (← right (p + 4)) != 0 then
    print ", left-delimiter "
    printDelimiter (p + 4)
  if (← left (p + 5)) != 0 || (← right (p + 5)) != 0 then
    print ", right-delimiter "
    printDelimiter (p + 5)
  printSubsidiaryData (p + 2) '\\'
  printSubsidiaryData (p + 3) '/'

/-- §692. Displays a noad's nucleus, subscript or superscript. -/
partial def printSubsidiaryData (p : Pointer) (mark : Char) : Proc Unit := proc do
  let kind ← link p
  if (← curLength) >= (← depthThreshold.get) then
    if kind != empty then print " []"
  else
    appendChar mark
    tempPtr.set p
    if kind == mathChar then
      printLn
      printCurrentString
      printFamAndChar p
    else if kind == subBox || kind == subMlist && (← info p) != null then showNodeList (← info p)
    else if kind == subMlist then
      printLn
      printCurrentString
      print "{}"
    flushChar

end

/-- §198. Displays a list within the limits that `\showboxdepth` and `\showboxbreadth` set. -/
def showBox (p : Pointer) : Proc Unit := proc do
  let breadth ← showBoxBreadth.get
  breadthMax.set (if breadth <= 0 then 5 else breadth)
  depthThreshold.set (min (← showBoxDepth.get) ((← poolSize) - (← poolPtr.get) - 1))
  showNodeList p
  printLn

end Tex.Engine

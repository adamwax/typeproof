import Tex.ETeX.Items
import Tex.ETeX.ScanTokens
import Tex.Engine.Conditionals
import Tex.Engine.FileNames
import Tex.PdfTeX.Conversions
import Tex.XeTeX.Conversions

/-!
# Expanding what is not a macro (§366–§378, §386)
-/

namespace Tex.Engine

/-- Whether the author wrote every token from `p` on. There can be a space after them. -/
private partial def arePlaced (p : Pointer) : Proc Bool := proc do
  if p == null then return true
  let next ← link p
  if (← places.get p) <= 0 then return next == null && (← info p) == spaceToken
  arePlaced next

/-- §372. Reads up to `\endcsname`, and puts back the control sequence whose name that is. It has the place of its name if
the author wrote all of that, as in `\begin{theorem}`. `\DeclareRobustCommand` keeps the text of a command under its name with a space after it,
which counts as the same name. -/
private def manufactureName : Proc Unit := proc do
  let list ← scanName
  let isMarking ← marksSources.get
  let first ← link list
  let own ← if ← if isMarking && first != null then arePlaced first else pure false then places.get first else pure 0
  let cs ← takeName list true
  curCs.set cs
  if (← eqType cs) == undefinedCsCmd then eqDefine cs relaxCmd tooBigChar
  curTok.set (csTokenFlag + cs)
  backInput
  if isMarking then places.set (← loc.get) own

/-- §368. Expands the token after the next one. -/
private def expandAfter : Proc Unit := proc do
  discard readToken
  backAfter do
    discard readToken
    if (← curCmd.get) > maxCommand then expand else backInput

/-- §369. Puts the current token back, and before it the frozen control sequence `cs`. -/
private def backMarked (cs : Pointer) : Proc Unit := proc do
  backInput
  let p ← getAvail
  setInfo p (csTokenFlag + cs)
  setLink p (← loc.get)
  start.set p
  loc.set p

/-- §369. Protects the next token from being expanded. -/
private def noExpand : Proc Unit := proc do
  getAnyToken getToken
  if (← curTok.get) >= csTokenFlag then backMarked frozenDontExpand else backInput

/-- §386. Puts a mark before the input, which can be one of a class above 0. -/
private def insertMark : Proc Unit := proc do
  let chr ← curChr.get
  let class_ ← if chr < marksCode then pure 0 else do
    scanRegisterNum
    curVal.get
  let mark ← if class_ == 0 then curMark.get (chr % marksCode) else do
    let p ← findSaElement markVal class_ false
    if p == null then pure null else saEntry p (chr % marksCode)
  if mark != null then beginTokenList mark markText

/-- The name of the command that was just read. If no definition mentions it, it is only in the line that it was read from. -/
private partial def nameRead : TexM String := do
  let cs ← curCs.get
  if cs < hashBase then return ""
  if cs != undefinedControlSequence then return decode (← stringBytes (← text cs))
  return .ofList (← lettersBefore (← loc.get) [])
where
  lettersBefore (k : Int32) (name : List Char) : TexM (List Char) := do
    let chr ← buffer.get (k - 1)
    if k <= (← start.get) || (← catCode chr) != letterCmd then return name
    lettersBefore (k - 1) (.ofNat chr.toNatClampNeg :: name)

/-- §370. The commands with programs in Lua get a message of their own, because nobody has misspelled them. -/
private def undefinedCommand : Proc Unit := proc do
  let name ← nameRead
  if ["directlua", "latelua"].contains name then
    printErr s!"\\{name} needs LuaTeX, which is not here"
    help #["Only LuaTeX runs programs in Lua. I'll forget about", "the command, but what it was for will be missing."]
  else
    printErr "Undefined control sequence"
    help #["The control sequence at the end of the top line",
      "of your error message was never \\def'ed. If you have",
      "misspelled it (e.g., `\\hobx'), type `I' and the correct",
      "spelling (e.g., `I\\hbox'). Otherwise just continue,",
      "and I'll forget about whatever was undefined."]
  error

mutual

/-- Reads the conditional that `\unless` negates, and expands it. -/
private partial def expandUnless : Proc Unit := proc do
  getToken
  let cmd ← curCmd.get
  let chr ← curChr.get
  if cmd == ifTestCmd && chr != ifCaseCode then
    curChr.set (chr + unlessCode)
    expandPrimitive cmd
  else
    printErr "You can't use `"
    printEsc "unless"
    print "' before `"
    printCmdChr cmd chr
    printChar '\''
    help #["Continue, and I'll forget that it ever happened."]
    backError

/-- Reads the token after `\pdfprimitive`, and expands the primitive with that name. If that is impossible, both go back
to the input, where they do what the primitive does. A token that is not the name of a primitive disappears. -/
private partial def expandNamed : Proc Unit := proc do
  getAnyToken getToken
  let some primitive ← primitiveNamed? (← curCs.get) | return
  if primitive.cmd <= maxCommand then backMarked frozenPrimitive
  else
    curCs.set 0
    curCmd.set primitive.cmd
    curChr.set primitive.chr
    curTok.set (charLimit * primitive.cmd + primitive.chr)
    expandPrimitive primitive.cmd

/-- §367. Expands a control sequence that is not a macro. -/
private partial def expandPrimitive (cmd : Int32) : Proc Unit := proc do
  if (← tracingCommands.get) > 1 then showCurCmdChr
  if cmd == expandAfterCmd then
    if (← curChr.get) == 0 then expandAfter else expandUnless
  else if cmd == ifTestCmd then conditional
  else if cmd == fiOrElseCmd then fiOrElse
  else if cmd == csNameCmd then manufactureName
  else if cmd == noExpandCmd then
    if (← curChr.get) == 0 then noExpand else expandNamed
  else if cmd == theCmd then insTheToks
  else if cmd == convertCmd then
    let chr ← curChr.get
    if chr >= xeTeXRevisionCode then convertWide else if chr >= pdfTeXRevisionCode then convertMore else convToks
  else if cmd == topBotMarkCmd then insertMark
  else if cmd == inputCmd then
    let chr ← curChr.get
    if chr == 1 then forceEof.set true
    else if chr == 2 then pseudoStart
    else if ← nameInProgress.get then insertRelax
    else startInput
  else undefinedCommand

end

set_option compiler.ignoreBorrowAnnotation true in
/-- §366 -/
@[export leantex_expand] def expandImpl : Proc Unit := proc do
  expandDepthCount.incr
  if (← expandDepthCount.get) >= (← config (·.expandDepth)) then overflow "expansion depth" (← config (·.expandDepth))
  let value ← curVal.get
  let level ← curValLevel.get
  let base ← radix.get
  let order ← curOrder.get
  let backup ← link (← backupHead)
  let cmd ← curCmd.get
  if cmd < callCmd then expandPrimitive cmd
  else if cmd < endTemplateCmd then macroCall
  else
    curTok.set (csTokenFlag + frozenEndv)
    backInput
  curVal.set value
  curValLevel.set level
  radix.set base
  curOrder.set order
  setLink (← backupHead) backup
  expandDepthCount.decr

end Tex.Engine

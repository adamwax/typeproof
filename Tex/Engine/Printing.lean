import Tex.Engine.Strings

/-!
# Printing (§54–§71)

`print` takes one of TeX's own messages as a Lean `String`. `printStr` takes the number of a string, and `printCharacter` the
code of a character, which it spells out if it is unprintable. Both are `print` in `tex.web`, where the number of a string of
one character is its code. So are the first 256 strings here.
-/

namespace Tex.Engine

/-- §56. Writes to the terminal without regard to `selector` or the length of lines. -/
def wterm (s : String) : Proc Unit := proc do (← env).termOut.modify (· ++ s.toUTF8)
def wtermLn (s : String) : Proc Unit := wterm (s ++ "\n")
/-- §56. Writes to the transcript without regard to `selector` or the length of lines. -/
def wlog (s : String) : Proc Unit := proc do (← env).logFile.modify (· ++ s.toUTF8)
def wlogLn (s : String) : Proc Unit := wlog (s ++ "\n")

/-- §34. Shows the user what has been printed so far. A process that stays shows it after the job. -/
def updateTerminal : Proc Unit := proc do
  let env ← env
  if env.knowledge?.isNone then env.terminal.write (← env.termOut.swap .empty)

private def writeByte (stream : Int32) (byte : UInt8) : Proc Unit := proc do
  (← env).writeFile.modify (·.modify stream.toNatClampNeg fun file => { file with bytes := file.bytes.push byte })

/-- §57. Ends the current line wherever printing goes. -/
def printLn : Proc Unit := proc do
  let setting ← selector.get
  if setting == termAndLog then
    wterm "\n"
    wlog "\n"
    termOffset.set 0
    fileOffset.set 0
  else if setting == logOnly then
    wlog "\n"
    fileOffset.set 0
  else if setting == termOnly then
    wterm "\n"
    termOffset.set 0
  else if setting < noPrint then writeByte setting '\n'.toUInt8

/-- Writes all bytes of a character in UTF-8 but the last, which it returns. They do not add to the length of the line. In
pdfTeX a character is one byte. -/
private def printLead (setting c : Int32) : Proc Int32 := proc do
  if !(← isXeTeX.get) then return c
  let bytes := utf8Bytes c
  for lead in bytes.dropLast do
    let byte := lead.toUInt32.toUInt8
    if setting == termAndLog || setting == termOnly then (← env).termOut.modify (·.push byte)
    if setting == termAndLog || setting == logOnly then (← env).logFile.modify (·.push byte)
    if setting == newString then if (← poolPtr.get) < (← poolSize) then appendChar lead
    if setting < noPrint then writeByte setting byte
    tally.incr
  return bytes.getLastD c

/-- §58. Prints one character; if it is `\newlinechar`, ends the line instead. -/
def printChar (c : Int32) : Proc Unit := proc do
  let setting ← selector.get
  if c == (← newLineChar.get) && setting < pseudo then
    printLn
    return
  let c ← if c >= 0x80 && setting != pseudo then printLead setting c else pure c
  let byte := c.toUInt32.toUInt8
  if setting == termAndLog then
    (← env).termOut.modify (·.push byte)
    (← env).logFile.modify (·.push byte)
    termOffset.incr
    fileOffset.incr
    if (← termOffset.get) == (← config (·.maxPrintLine)) then
      wterm "\n"
      termOffset.set 0
    if (← fileOffset.get) == (← config (·.maxPrintLine)) then
      wlog "\n"
      fileOffset.set 0
  else if setting == logOnly then
    (← env).logFile.modify (·.push byte)
    fileOffset.incr
    if (← fileOffset.get) == (← config (·.maxPrintLine)) then printLn
  else if setting == termOnly then
    (← env).termOut.modify (·.push byte)
    termOffset.incr
    if (← termOffset.get) == (← config (·.maxPrintLine)) then printLn
  else if setting == pseudo then
    let tally ← tally.get
    if tally < (← trickCount.get) then trickBuf.set (tally % (← config (·.errorLine))) c
  else if setting == newString then
    if (← poolPtr.get) < (← poolSize) then appendChar c
  else if setting < noPrint then writeByte setting byte
  tally.incr

/-- Prints one of TeX's own messages. -/
def print (s : String) : Proc Unit := proc do
  if ← isXeTeX.get then for c in s.toList do printChar c
  else for byte in s.toUTF8 do printChar ⟨byte.toUInt32⟩

/-- Prints string `s` as it is. -/
private partial def printPlain (s : StrNumber) : Proc Unit := proc do
  go (← strStart.get s) (← strStart.get (s + 1))
where
  go (k stop : Int32) : Proc Unit := proc do
    if k < stop then
      let c ← poolCharacter k
      printChar c
      go (k + (← poolSizeOf c)) stop

/-- §59. Prints a character, spelled out if it is unprintable. -/
def printCharacter (c : Int32) : Proc Unit := proc do
  let setting ← selector.get
  if c >= ' ' && c <= '~' || c > 255 || setting > pseudo then printChar c
  else
    let lineEnd ← newLineChar.get
    if c == lineEnd && setting < pseudo then printLn
    else
      newLineChar.set (-1)
      printPlain c
      newLineChar.set lineEnd

/-- §60. Prints string `s`, spelling out each unprintable character in it. -/
partial def slowPrint (s : StrNumber) : Proc Unit := proc do
  if s < 0 || s >= (← strPtr.get) then print "???"
  else if s < 256 then printCharacter s
  else go (← strStart.get s) (← strStart.get (s + 1))
where
  go (k stop : Int32) : Proc Unit := proc do
    if k < stop then
      let c ← poolCharacter k
      printCharacter c
      go (k + (← poolSizeOf c)) stop

/-- §59. Prints string `s`. XeTeX spells out the unprintable characters here, too. -/
def printStr (s : StrNumber) : Proc Unit := proc do
  if s < 256 || s >= (← strPtr.get) then slowPrint s
  else if ← isXeTeX.get then slowPrint s
  else printPlain s

/-- §62. Prints `s` at the beginning of a line. In a file, which only `\showstream` lets this write to, a blank line comes
first. -/
def printNl (s : String) : Proc Unit := proc do
  let setting ← selector.get
  if setting < noPrint || (← termOffset.get) > 0 && odd setting || (← fileOffset.get) > 0 && setting >= logOnly then
    printLn
  print s

/-- Prints whole lines, however long they are. -/
def printLines (s : String) : Proc Unit := proc do
  printNl ""
  let setting ← selector.get
  if setting == termAndLog || setting == termOnly then wtermLn s
  if setting == termAndLog || setting == logOnly then wlogLn s

private def printEscapeChar : Proc Unit := proc do
  let c ← escapeChar.get
  if c >= 0 && c <= (← maxChar) then printCharacter c

/-- §63. Prints the escape character and a name. -/
def printEsc (name : String) : Proc Unit := proc do
  printEscapeChar
  print name
def printEscStr (name : StrNumber) : Proc Unit := proc do
  printEscapeChar
  slowPrint name
private def printEscCharacter (name : Int32) : Proc Unit := proc do
  printEscapeChar
  printCharacter name

/-- §65 -/
partial def printInt (n : Int32) : Proc Unit := proc do
  if n < 0 then printChar '-'
  digits (abs n).toUInt32
where
  digits (n : UInt32) : Proc Unit := proc do
    if n > 9 then digits (n / 10)
    printChar ('0' + ⟨n % 10⟩)

/-- §66. Prints the last two digits of a number. -/
def printTwo (n : Int32) : Proc Unit := proc do
  let n := abs n % 100
  printChar ('0' + n / 10)
  printChar ('0' + n % 10)

/-- §67. Prints a nonnegative number in hexadecimal. -/
def printHex (n : Int32) : Proc Unit := proc do
  printChar '"'
  print (String.ofList (Nat.toDigits 16 n.toNatClampNeg)).toUpper

/-- §69. Prints a positive number in roman numerals, and nothing for any other number. -/
partial def printRomanInt (n : Int32) : Proc Unit := go 0 1000 n
where
  /-- Each numeral is followed by how many times the next one it is worth. -/
  numerals : ByteArray := "m2d5c2l5x2v5i".toUTF8
  numeral (j : Nat) : Int32 := ⟨(numerals.get! j).toUInt32⟩
  go (j : Nat) (v n : Int32) : Proc Unit := proc do
    if n >= v then
      printChar (numeral j)
      go j v (n - v)
    else if n > 0 then
      let factor := numeral (j + 1) - '0'
      let (k, u) := if factor == 2 then (j + 4, v / 2 / (numeral (j + 3) - '0')) else (j + 2, v / factor)
      if n + u >= v then
        printChar (numeral k)
        go j v (n + u)
      else go (j + 2) (v / factor) n

/-- §70. Prints the string being built. -/
def printCurrentString : Proc Unit := proc do
  for j in upTo (← strStart.get (← strPtr.get)) ((← poolPtr.get) - 1) do printChar (← poolChar j)

/-- §245. Starts a trace, which the terminal shows only if `\tracingonline` is positive. -/
def beginDiagnostic : Proc Unit := proc do
  oldSetting.set (← selector.get)
  if (← tracingOnline.get) <= 0 && (← selector.get) == termAndLog then
    selector.decr
    if (← history.get) == spotless then history.set warningIssued

/-- Starts a note about a file or a program. It goes where a trace would, but does not count as a warning. -/
def beginNote : Proc Unit := proc do
  oldSetting.set (← selector.get)
  let transcript := if (← tracingOnline.get) <= 0 then logOnly else termAndLog
  selector.set (if ← logOpened.get then transcript else termOnly)

/-- §245. Ends a trace or a note. -/
def endDiagnostic (blankLine : Bool) : Proc Unit := proc do
  printNl ""
  if blankLine then printLn
  selector.set (← oldSetting.get)

/-- §262. Prints a control sequence so that it could be read back. -/
def printCs (p : Pointer) : Proc Unit := proc do
  if p < activeBase then printEsc "IMPOSSIBLE."
  else if p < singleBase then printCharacter (p - activeBase)
  else if p < nullCs then
    printEscCharacter (p - singleBase)
    if (← catCode (p - singleBase)) == letterCmd || p - singleBase > 0xFFFF then printChar ' '
  else if p == nullCs then
    printEsc "csname"
    printEsc "endcsname"
    printChar ' '
  else if p >= undefinedControlSequence then printEsc "IMPOSSIBLE."
  else if (← text p) < 0 || (← text p) >= (← strPtr.get) then printEsc "NONEXISTENT."
  else
    printEscStr (← text p)
    printChar ' '

/-- §263. Prints a control sequence without a space after it. -/
def sprintCs (p : Pointer) : Proc Unit := proc do
  if p < singleBase then printCharacter (p - activeBase)
  else if p < nullCs then printEscCharacter (p - singleBase)
  else if p == nullCs then
    printEsc "csname"
    printEsc "endcsname"
  else printEscStr (← text p)

/-- Whether a string has a space in it. -/
private def hasSpace (s : StrNumber) : Proc Bool := proc do
  for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do
    if (← poolChar k) == ' ' then return true
  return false

/-- §518. Prints a file name as XeTeX does. If there is a quotation mark in it, those around it are of the other kind. -/
private def printWideFileName (parts : List StrNumber) : Proc Unit := proc do
  let text := (decode (← parts.foldlM (init := .empty) fun bytes s => return bytes ++ (← stringBytes s))).toList
  let isMark (c : Char) : Bool := c == '"' || c == '\''
  let other (c : Char) : Char := if c == '"' then '\'' else '"'
  let mut quote := ((text.find? isMark).map other).getD '"'
  let isQuoted := text.any fun c => c == ' ' || isMark c
  if isQuoted then printChar quote
  for c in text do
    if c == quote then
      printChar quote
      quote := other quote
      printChar quote
    printCharacter c
  if isQuoted then printChar quote

/-- §518. Prints a file name, in quotation marks if they are needed in extended mode to read it back. -/
def printFileName (name area ext : StrNumber) : Proc Unit := proc do
  if ← isXeTeX.get then return ← printWideFileName [area, name, ext]
  let isQuoted ← if ← eTeXMode.get then pure ((← hasSpace area) || (← hasSpace name) || (← hasSpace ext)) else pure false
  if isQuoted then printChar '"'
  slowPrint area
  slowPrint name
  slowPrint ext
  if isQuoted then printChar '"'

/-- §1261. Prints the name of font `f`. That of an OpenType font is in quotation marks. -/
def printFontName (f : Int32) : Proc Unit := proc do
  let name ← fontName.get f
  if !(← isOpenType f) then return ← slowPrint name
  let quote := if (decode (← stringBytes name)).contains '"' then '\'' else '"'
  printChar quote
  slowPrint name
  printChar quote

end Tex.Engine

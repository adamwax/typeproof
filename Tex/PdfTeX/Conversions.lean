import Tex.Clock
import Tex.PdfTeX.Arguments
import Tex.PdfTeX.FontNames
import Tex.PdfTeX.Md5
import Tex.PdfTeX.Pattern

/-!
# pdfTeX's commands that turn something into characters

They are expanded like `\number`.
-/

namespace Tex.Engine

open PdfTex (Randoms Pattern)

/-! ## Texts -/

private def digit (n : Nat) : UInt8 := (if n < 10 then n + 48 else n + 55).toUInt8

/-- Appends a byte as two hexadecimal digits. -/
private def pushHex (bytes : ByteArray) (byte : UInt8) : ByteArray :=
  (bytes.push (digit (byte.toNat / 16))).push (digit (byte.toNat % 16))

private def toHex (bytes : ByteArray) : ByteArray := bytes.foldl (init := .empty) pushHex

/-- Reads pairs of hexadecimal digits, and leaves out everything else. -/
private def ofHex (text : ByteArray) : ByteArray :=
  let (bytes, first?) := text.foldl (init := (ByteArray.empty, none)) fun (bytes, first?) byte =>
    match digit? byte, first? with
    | none, _ => (bytes, first?)
    | some d, none => (bytes, some d)
    | some d, some first => (bytes.push (16 * first + d), none)
  first?.elim bytes fun first => bytes.push (16 * first)
where
  digit? (byte : UInt8) : Option UInt8 :=
    if byte >= 48 && byte <= 57 then some (byte - 48)
    else if byte >= 65 && byte <= 70 then some (byte - 55)
    else if byte >= 97 && byte <= 102 then some (byte - 87)
    else none

private def isPrintable (byte : UInt8) : Bool := byte > 32 && byte < 127

/-- What a text looks like in a PDF string, between the parentheses. -/
def escapeString (text : ByteArray) : ByteArray :=
  text.foldl (init := .empty) fun out byte =>
    if !isPrintable byte then
      (((out.push '\\'.toUInt8).push (digit (byte.toNat / 64))).push (digit (byte.toNat / 8 % 8))).push (digit (byte.toNat % 8))
    else if byte == '('.toUInt8 || byte == ')'.toUInt8 || byte == '\\'.toUInt8 then (out.push '\\'.toUInt8).push byte
    else out.push byte

/-- What a text looks like in a PDF name, after the slash. A name cannot have a byte that is 0. -/
def escapeName (text : ByteArray) : ByteArray :=
  text.foldl (init := .empty) fun out byte =>
    if byte == 0 then out
    else if isPrintable byte && !"#%()/<>[]{}".contains (Char.ofNat byte.toNat) then out.push byte
    else pushHex (out.push '#'.toUInt8) byte

/-- Reads two texts, and returns -1, 0 or 1 if the first one comes before the second, is equal to it or comes after it. The
order is that of XeTeX, too, which goes by UTF-16. There, the characters from U+10000 on come before the 8192 before them. -/
private def compareTexts : Proc Int32 := proc do
  let isWide ← isXeTeX.get
  let key (text : ByteArray) : Array UInt8 :=
    if isWide then text.data.map fun byte => if byte == 0xEE || byte == 0xEF then byte + 16 else byte else text.data
  let first ← scanPdfText
  let second ← scanPdfText
  return match compare (key first) (key second) with
    | .lt => -1
    | .eq => 0
    | .gt => 1

/-! ## Patterns -/

/-- Reads a pattern and a text, and finds the first match. Returns 1 if there is one, 0 if there is none, and -1 if the
pattern is wrong. -/
private def matchText : Proc Int32 := proc do
  let ignoresCase ← scanKeyword "icase"
  let count ← if ← scanKeyword "subcount" then do
      scanInt
      curVal.get
    else pure (-1)
  let pattern ← scanPdfText
  let text ← scanPdfText
  match Pattern.parse pattern ignoresCase with
  | .error message =>
    warnAbout "" s!"pdftex: \\pdfmatch: {message}"
    return -1
  | .ok (pattern, groups) =>
    let lower (byte : UInt8) : UInt8 := if byte >= 65 && byte <= 90 then byte + 32 else byte
    let places? := pattern.find? groups (if ignoresCase then ⟨text.data.map lower⟩ else text)
    let kept := (places?.getD #[]).take (if count < 0 then 10 else count.toNatClampNeg)
    let matched := kept.map (·.map fun (start, stop) => (start, text.extract start stop))
    (← env).pdf.modify ({ · with matched })
    return if places?.isSome then 1 else 0

/-- Reads the number of a group in the last pattern, and returns where it matched and what. -/
private def lastMatch : TexM ByteArray := do
  scanInt
  let n ← curVal.get
  if n < 0 then
    printErr "Bad match number"
    help #["Since I expected zero or a positive number,", "I changed this one to zero."]
    intError n
  match (← (← env).pdf.get).matched.getD n.toNatClampNeg none with
  | some (start, text) => return s!"{start}->".toUTF8 ++ text
  | none => return "-1->".toUTF8

/-! ## Files and dates -/

/-- A date and time as PDF writes it, `offset` minutes ahead of UTC. -/
private def pdfDate (offset year month day hour minute second : Int) : String :=
  let pad (width : Nat) (n : Int) : String := "".pushn '0' (width - (toString n).length) ++ toString n
  let zone :=
    if offset == 0 then "Z"
    else s!"{if offset < 0 then "-" else "+"}{pad 2 (offset.natAbs / 60)}'{pad 2 (offset.natAbs % 60)}'"
  s!"D:{pad 4 year}{pad 2 month}{pad 2 day}{pad 2 hour}{pad 2 minute}{pad 2 second}{zone}"

/-- When the job started. -/
def creationDate : TexM String := do
  let config ← config id
  let time := config.time.toInt
  return pdfDate config.utcOffset.toInt config.year.toInt config.month.toInt config.day.toInt (time / 60) (time % 60)
    config.second.toInt

/-- Reads the name of a file, and returns when the file was last changed, or nothing if there is none. -/
private def fileDate : TexM String := do
  let some seconds ← askInput (·.modified) (← scanPdfFile) | return ""
  let offset ← config (·.utcOffset.toInt)
  let date := localTime (.ofSecondsSinceUnixEpoch (.ofInt seconds)) offset
  return pdfDate offset date.year.toInt date.month.val date.day.val date.hour.val date.minute.val date.second.val

private def readPdfFile : TexM (Option ByteArray) := do return (← findInput (← scanPdfFile)).map (·.2)

/-- Reads a number after `keyword`, which is 0 if the keyword is missing or the number is negative. -/
private def scanCount (keyword what : String) : TexM Nat := do
  if !(← scanKeyword keyword) then return 0
  scanInt
  let n ← curVal.get
  if n < 0 then
    printErr s!"Bad {what}"
    help #[s!"A {what} must be between 0 and 2^\{31}-1,", "I changed this one to zero."]
    intError n
  return n.toNatClampNeg

/-- Reads the name of a file, and returns a part of the file. -/
private def dumpFile : TexM ByteArray := do
  let offset ← scanCount "offset" "file offset"
  let length ← scanCount "length" "dump length"
  let some bytes ← readPdfFile | return .empty
  return toHex (bytes.extract offset (offset + length))

/-- Reads a text or the name of a file, and returns the checksum. -/
private def checksum : TexM ByteArray := do
  let bytes? ← if ← scanKeyword "file" then readPdfFile else some <$> scanPdfText
  return bytes?.elim .empty (toHex <| PdfTex.md5 ·)

/-! ## Random numbers -/

/-- Takes the next random number. -/
private def takeRandom (next : Randoms → Int × Randoms) : Proc Int32 := proc do
  (← env).pdf.modifyGet fun state =>
    let (n, randoms) := next state.randoms
    (Int32.ofInt n, { state with randoms })

/-- Starts another sequence of random numbers. -/
def seedRandoms (seed : Int32) : Proc Unit := proc do
  let seed := abs seed
  pdfItems.set (pdfRandomSeedCode - pdfTeXVersionCode) seed
  (← env).pdf.modify ({ · with randoms := .ofSeed seed.toInt })

/-! ## Fonts, objects and boxes -/

/-- Reads a font other than `\nullfont`. Errors are about `place`. -/
def scanRealFont (place : String := "font") : Proc Int32 := proc do
  scanFontIdent
  let f ← curVal.get
  if f == nullFont then pdfError place "invalid font identifier"
  return f

/-- Reads a font that has a name in the PDF, and returns it with the number in that name. -/
def scanNamedFont : TexM (Int32 × Nat) := do
  let f ← scanRealFont
  if ← isVirtualFont f then pdfError "font" "command cannot be used with virtual font"
  return (f, ← fontNumber f)

/-- Reads a font, and returns the PDF's object for it. -/
private def scanFontObject : TexM Nat := do
  let (f, _) ← scanNamedFont
  let name := decode (← stringBytes (← fontName.get f))
  if let some (_, object) := (← (← env).pdf.get).extras.fontObjects.find? (·.1 == name) then return object
  let object ← newObject
  (← env).pdf.modify fun state =>
    { state with extras.fontObjects := state.extras.fontObjects.push (name, object) }
  return object

/-- Reads the number of an image and the number of one of its corners, and returns a coordinate of that. -/
private def scanImageCorner : Proc Scaled := proc do
  scanInt
  let object ← curVal.get
  let state ← (← env).pdf.get
  let some k := state.images.findIdx? (Int32.ofNat ·.object == object)
    | pdfError "ext1" "cannot find referenced object"
      return 0
  scanInt
  let corner ← curVal.get
  if corner < 1 || corner > 4 then
    pdfError "pdfximagebbox" "invalid parameter"
    return 0
  return (state.imageBoxes.getD k #[]).getD (corner.toNatClampNeg - 1) 0

/-- Reads the number of a form, and returns the one in its name. -/
private def scanFormName : Proc Int32 := proc do
  scanInt
  let object ← curVal.get
  let some k := (← (← env).pdf.get).forms.findIdx? (Int32.ofNat ·.object == object)
    | pdfError "ext1" "cannot find referenced object"
      return 0
  return Int32.ofNat (k + 1)

/-- Reads the number of a class of insertions, and returns how much there is of it on the current page. -/
private def insertionHeight : Proc Scaled := proc do
  scanEightBitInt
  let n ← curVal.get
  let first ← pageInsHead
  let mut p ← link first
  while p != first do
    if (← subtype p) == n then return ← height p
    p := ← link p
  return 0

/-- Reads the number of a box, and returns the width of the kern that `\pdfprotrudechars` put on one `side` of it. That is 0
if anything that can be seen comes before the kern on that side, such as the `\parfillskip` of a paragraph's last line. -/
private def marginKern (side : Int32) : Proc Scaled := proc do
  scanInt
  let n ← curVal.get
  let b ← if n >= 0 && n <= 32767 then fetchBox n else pure null
  let isList ← if b == null then pure false else pure ((← type b) == hlistNode && ((← isXeTeX.get) || (← listPtr b) != null))
  if !isList then
    pdfError "marginkern" "a non-empty hbox expected"
    return 0
  let margin := glueSubtype (if side == leftSide then leftSkip else rightSkip)
  let mut p ← listPtr b
  let mut found := 0
  while p != null do
    let isCharacter ← isCharNode p
    if !isCharacter && (← type p) == marginKernNode && (← subtype p) == side then
      found := ← width p
      if side == leftSide then return found
    else if isCharacter || !((← isInvisible p) || (← type p) == glueNode && (← subtype p) == margin) then
      if side == leftSide then return 0
      found := 0
    p := ← link p
  return found

/-- Reads the operators that a new color stack starts with, and returns its number. -/
private def newColorStack : Proc Int32 := proc do
  let isForPages ← scanKeyword "page"
  let isDirect ← scanKeyword "direct"
  let current ← scanPdfText
  (← env).pdf.modifyGet fun state =>
    (Int32.ofNat state.colorStacks.size,
      { state with colorStacks := state.colorStacks.push { onPages := { current }, isDirect, isForPages } })

/-! ## All of them -/

/-- Puts characters before the rest of the input as tokens. -/
private def insertBytes (bytes : ByteArray) : Proc Unit := proc do
  let head ← tempHead
  setLink head null
  let mut p := head
  for byte in bytes do
    p := ← storeNewToken p (if byte == 32 then spaceToken else otherToken + ⟨byte.toUInt32⟩)
  insList (← link head)

/-- What pdfTeX's `\pdftexbanner` says is here about this program. -/
private def banner : String := "This is Typeproof, which does what pdfTeX 1.40.29 does"

/-- §470. Carries out one of pdfTeX's commands that turn something into characters. -/
def convertMore : Proc Unit := proc do
  let c ← curChr.get
  if c == expandedCode then
    let list ← scanExpandedText
    insList (← link list)
    freeAvail list
  else if c == pdfFontSizeCode then
    let f ← scanRealFont
    scaled (← fontSize.get f)
  else if c == pdfXimageBboxCode then scaled (← scanImageCorner)
  else if c == pdfInsertHtCode then scaledOrNone (← insertionHeight)
  else if c == leftMarginKernCode || c == rightMarginKernCode then
    scaledOrNone (← marginKern (if c == leftMarginKernCode then leftSide else rightSide))
  else insertBytes (← conversion c)
where
  scaledOrNone (x : Scaled) : Proc Unit := proc do if x == 0 then insertBytes "0pt".toUTF8 else scaled x
  scaled (x : Scaled) : Proc Unit := proc do
    discard <| printedToks do
      printScaled x
      print "pt"
    insList (← link (← tempHead))
  number (x : Int32) : ByteArray := (toString x).toUTF8
  conversion (c : Int32) : TexM ByteArray := do
    if c == pdfTeXRevisionCode then return "29".toUTF8
    else if c == pdfTeXBannerCode then return banner.toUTF8
    else if c == pdfStrCmpCode then return number (← compareTexts)
    else if c == pdfEscapeStringCode then return escapeString (← scanPdfText)
    else if c == pdfEscapeNameCode then return escapeName (← scanPdfText)
    else if c == pdfEscapeHexCode then return toHex (← scanPdfText)
    else if c == pdfUnescapeHexCode then return ofHex (← scanPdfText)
    else if c == pdfCreationDateCode then return (← creationDate).toUTF8
    else if c == pdfFileModDateCode then return (← fileDate).toUTF8
    else if c == pdfFileSizeCode then return (← askInput (·.size) (← scanPdfFile)).elim .empty fun size => (toString size).toUTF8
    else if c == pdfFileDumpCode then dumpFile
    else if c == pdfMdFiveSumCode then checksum
    else if c == pdfMatchCode then return number (← matchText)
    else if c == pdfLastMatchCode then lastMatch
    else if c == pdfFontNameCode then return (toString (← scanNamedFont).2).toUTF8
    else if c == pdfFontObjNumCode then return (toString (← scanFontObject)).toUTF8
    else if c == pdfPageRefCode then
      scanInt
      let page ← curVal.get
      if page > 0 then return (toString (← pageObject page.toNatClampNeg)).toUTF8
      pdfError "pageref" "invalid page number"
      return number 0
    else if c == pdfXformNameCode then return number (← scanFormName)
    else if c == pdfUniformDeviateCode then
      scanInt
      let limit ← curVal.get
      return number (← takeRandom (·.uniform limit.toInt))
    else if c == pdfNormalDeviateCode then return number (← takeRandom Randoms.normal)
    else return number (← newColorStack)

end Tex.Engine

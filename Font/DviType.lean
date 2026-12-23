import Font.Pascal

/-!
DVItype, version 3.6: checks a DVI file and shows what is in it.

A port of Knuth's `dvitype.web`. Its listing follows the original character for character. Fonts,
characters, and stack levels are not limited in number, so its "capacity exceeded" messages are gone.
-/

namespace Font.DviType

def banner : String := "This is DVItype, Version 3.6"

/-- How much to show. -/
inductive Level where
  | errorsOnly
  | terse
  | mnemonics
  | verbose
  /-- As `verbose`, but the postamble is read first. -/
  | theWorks
deriving BEq, Repr, Inhabited

def Level.toNat (level : Level) : Nat :=
  level.ctorIdx

def Level.ofNat? : Nat → Option Level
  | 0 => some .errorsOnly
  | 1 => some .terse
  | 2 => some .mnemonics
  | 3 => some .verbose
  | 4 => some .theWorks
  | _ => none

private def Level.description : Level → String
  | .errorsOnly => "showing bops, fonts, and error messages only"
  | .terse => "terse"
  | .mnemonics => "mnemonics"
  | .verbose => "verbose"
  | .theWorks => "the works"

structure Options where
  level : Level := .theWorks
  /-- Values that `\count0`, `\count1`, ... must have on the first page to show; `none` matches all. -/
  startPage : Array (Option Int) := #[none]
  maxPages : Nat := 1000000
  /-- Pixels per inch of an imaginary output device. -/
  resolution : Float := 300
  /-- Replaces the magnification of the file if it is positive. -/
  magnification : Int := 0

/-! ## State -/

private structure FontInfo where
  number : Int
  name : ByteArray
  checkSum : Int
  scaledSize : Int
  designSize : Int
  /-- Horizontal motions smaller than this are kerns rather than spaces. -/
  space : Int
  firstChar : Nat
  /-- The width in DVI units and in pixels of each character from `firstChar` on. -/
  widths : Array (Option (Int × Int))
deriving Inhabited

private structure Position where
  h : Int := 0
  v : Int := 0
  w : Int := 0
  x : Int := 0
  y : Int := 0
  z : Int := 0
  /-- `h` in pixels -/
  hh : Int := 0
  /-- `v` in pixels -/
  vv : Int := 0
deriving Inhabited

private structure Context where
  options : Options
  dvi : ByteArray
  readTfm : String → IO (Option ByteArray)
  write : String → IO Unit

private structure State where
  /-- The location of the next byte to read. -/
  curLoc : Nat := 0
  fonts : Array FontInfo := #[]
  inPostamble : Bool := false
  numerator : Int := 1
  denominator : Int := 1
  mag : Int := 1000
  /-- DVI units per absolute TFM unit. -/
  tfmConv : Float := 0
  /-- Pixels per DVI unit without the magnification. -/
  trueConv : Float := 0
  /-- Pixels per DVI unit. -/
  conv : Float := 0
  /-- Is the current command being shown? -/
  showing : Bool := false
  text : String := ""
  position : Position := {}
  stack : Array Position := #[]
  curFont : Option Nat := none
  maxV : Int := 2 ^ 31 - 100
  maxH : Int := 2 ^ 31 - 100
  maxStack : Option Nat := none
  maxVSoFar : Int := 0
  maxHSoFar : Int := 0
  maxStackSoFar : Nat := 0
  totalPages : Nat := 0
  pageCount : Nat := 0
  counts : Array Int := .replicate 10 0
  started : Bool := false
  oldBackpointer : Int := -1

/-- Raised when the file is too damaged for the program to go on. -/
private structure Abort where

private abbrev M := ReaderT Context (StateRefT State (ExceptT Abort IO))

private def print (text : String) : M Unit := do
  (← read).write text

private def printLn (text : String) : M Unit := do
  print text
  print "\n"

private def badDvi {α : Type} (message : String) : M α := do
  printLn s!" Bad DVI file: {message}!"
  throw {}

private def displayChar (byte : UInt8) : Char :=
  if 0x20 ≤ byte && byte ≤ 0x7e then Char.ofNat byte.toNat else '?'

private def displayBytes (bytes : ByteArray) : String :=
  bytes.foldl (fun text byte => text.push (displayChar byte)) ""

/-! ## Reading bytes -/

private def atEof : M Bool :=
  return (← get).curLoc ≥ (← read).dvi.size

/-- Read `count` bytes as an unsigned number. Past the end of the file, as in TeX Live's version, a single
byte is 0 and leaves `curLoc` alone, while numbers of several bytes go on through bytes of 255. -/
private def getUnsigned (count : Nat) : M Nat := do
  let { dvi, .. } ← read
  let { curLoc, .. } ← get
  if count > 1 || curLoc < dvi.size then
    modify fun s => { s with curLoc := curLoc + count }
  let missing := if count > 1 then 255 else 0
  let mut value := 0
  for i in [0:count] do
    value := 256 * value + (dvi[curLoc + i]?.getD missing).toNat
  return value

private def getSigned (count : Nat) : M Int := do
  let value ← getUnsigned count
  return if value < 2 ^ (8 * count - 1) then value else (value : Int) - 2 ^ (8 * count)

private def getByte : M Nat := getUnsigned 1

private def signedQuad : M Int := getSigned 4

private def moveToByte (loc : Nat) : M Unit :=
  modify fun s => { s with curLoc := loc }

/-! ## Commands -/

private def set1 : Nat := 128
private def setRule : Nat := 132
private def put1 : Nat := 133
private def putRule : Nat := 137
private def nop : Nat := 138
private def bop : Nat := 139
private def eop : Nat := 140
private def right1 : Nat := 143
private def w0 : Nat := 147
private def x0 : Nat := 152
private def down1 : Nat := 157
private def y0 : Nat := 161
private def z0 : Nat := 166
private def fntNum0 : Nat := 171
private def fnt1 : Nat := 235
private def xxx1 : Nat := 239
private def fntDef1 : Nat := 243
private def pre : Nat := 247
private def post : Nat := 248
private def postPost : Nat := 249

/-- Identifies the kind of DVI files that this program understands. -/
private def idByte : Nat := 2

private inductive Command where
  | setChar (code : Int)
  | set (bytes : Nat) (code : Int)
  | put (bytes : Nat) (code : Int)
  | setRule (height : Int)
  | putRule (height : Int)
  | nop
  | bop
  | eop
  | push
  | pop
  | right (bytes : Nat) (amount : Int)
  /-- A motion by `w`, whose value changes first if `bytes` is not zero. -/
  | w (bytes : Nat) (amount : Int)
  | x (bytes : Nat) (amount : Int)
  | down (bytes : Nat) (amount : Int)
  | y (bytes : Nat) (amount : Int)
  | z (bytes : Nat) (amount : Int)
  | fntNum (number : Int)
  | fnt (bytes : Nat) (number : Int)
  | xxx (length : Int)
  | fntDef (bytes : Nat) (number : Int)
  | pre
  | post
  | postPost
  | undefined (opcode : Nat)

/-- Read an opcode and its first parameter. -/
private def getCommand : M Command := do
  let o ← getByte
  let { position, .. } ← get
  let number (command : Nat → Int → Command) (first : Nat) : M Command := do
    let bytes := o - first + 1
    command bytes <$> if bytes < 4 then Int.ofNat <$> getUnsigned bytes else signedQuad
  let motion (command : Nat → Int → Command) (zeroth : Nat) (current : Int) : M Command := do
    let bytes := o - zeroth
    command bytes <$> if bytes == 0 then pure current else getSigned bytes
  if o < set1 then
    return .setChar o
  else if o < setRule then
    number .set set1
  else if o == setRule then
    return .setRule (← signedQuad)
  else if o < putRule then
    number .put put1
  else if o == putRule then
    return .putRule (← signedQuad)
  else if o == nop then
    return .nop
  else if o == bop then
    return .bop
  else if o == eop then
    return .eop
  else if o == eop + 1 then
    return .push
  else if o < right1 then
    return .pop
  else if o < w0 then
    motion .right (right1 - 1) 0
  else if o < x0 then
    motion .w w0 position.w
  else if o < down1 then
    motion .x x0 position.x
  else if o < y0 then
    motion .down (down1 - 1) 0
  else if o < z0 then
    motion .y y0 position.y
  else if o < fntNum0 then
    motion .z z0 position.z
  else if o < fnt1 then
    return .fntNum (o - fntNum0 : Nat)
  else if o < xxx1 then
    number .fnt fnt1
  else if o < fntDef1 then
    number (fun _ length => .xxx length) xxx1
  else if o < pre then
    number .fntDef fntDef1
  else if o == pre then
    return .pre
  else if o == post then
    return .post
  else if o == postPost then
    return .postPost
  else
    return .undefined o

/-! ## Fonts -/

private def pixelRound (x : Int) : M Int :=
  return Pascal.round ((← get).conv * Float.ofInt x)

private structure TfmWidths where
  checkSum : Int
  designSize : Int
  firstChar : Nat
  widths : Array (Option Int)

/--
The widths in a TFM file, for a font whose size is `z` DVI units. Every program that reads DVI files
must compute them in this way, to the last bit.
-/
private def readWidths (tfm : ByteArray) (tfmConv : Float) (z : Int) : Option TfmWidths := do
  let byte (loc : Nat) : Option Nat := UInt8.toNat <$> tfm[loc]?
  let pair (loc : Nat) : Option Nat := return 256 * (← byte loc) + (← byte (loc + 1))
  let quad (loc : Nat) : Option Nat := return 2 ^ 16 * (← pair loc) + (← pair (loc + 2))
  let headerLength ← pair 2
  let lastChar ← pair 6
  let firstChar := min (← pair 4) (lastChar + 1)
  let widthCount ← pair 8
  guard (widthCount != 0 && widthCount ≤ 256)
  let checkSum ← quad 24
  let designSize ← quad 28
  guard (designSize < 2 ^ 31)
  let mut alpha : Nat := 16
  let mut size := z.toNat
  while size ≥ 2 ^ 23 do
    size := size / 2
    alpha := alpha + alpha
  let beta := 256 / alpha
  let charBase := 24 + 4 * headerLength
  let widthBase := charBase + 4 * (lastChar + 1 - firstChar)
  let mut table : Array Int := #[]
  for k in [0:widthCount] do
    let loc := widthBase + 4 * k
    let sign ← byte loc
    guard (sign == 0 || sign == 255)
    let magnitude := (((← byte (loc + 3)) * size / 256 + (← byte (loc + 2)) * size) / 256
      + (← byte (loc + 1)) * size) / beta
    table := table.push (if sign == 0 then magnitude else (magnitude : Int) - alpha * size)
  guard (table[0]? == some 0)
  let mut widths : Array (Option Int) := #[]
  for k in [0:lastChar + 1 - firstChar] do
    let index ← byte (charBase + 4 * k)
    guard (index ≤ widthCount)
    widths := widths.push (if index == 0 then none else table[index]?.getD 0)
  return {
    checkSum := if checkSum < 2 ^ 31 then checkSum else (checkSum : Int) - 2 ^ 32
    designSize := Pascal.round (tfmConv * designSize.toFloat)
    firstChar, widths }

private def loadFont (number : Int) (name : ByteArray) (checkSum scaledSize designSize : Int) :
    M Unit := do
  let inRange (size : Int) := 0 < size && size < 2 ^ 27
  match ← (← read).readTfm (displayBytes name) with
  | none => print "---not loaded, TFM file can't be opened!"
  | some tfm =>
    if !inRange scaledSize then
      print s!"---not loaded, bad scale ({scaledSize})!"
    else if !inRange designSize then
      print s!"---not loaded, bad design size ({designSize})!"
    else
      let { tfmConv, trueConv, conv, .. } ← get
      match readWidths tfm tfmConv scaledSize with
      | none => printLn "---not loaded, TFM file is bad"
      | some found =>
        if checkSum != 0 && found.checkSum != 0 && checkSum != found.checkSum then
          printLn "---beware: check sums do not agree!"
          printLn s!"   ({checkSum} vs. {found.checkSum})"
          print "   "
        if (found.designSize - designSize).natAbs > 2 then
          printLn "---beware: design sizes do not agree!"
          printLn s!"   ({designSize} vs. {found.designSize})"
          print "   "
        print s!"---loaded at size {scaledSize} DVI units"
        let percent := Pascal.round
          (100.0 * conv * Float.ofInt scaledSize / (trueConv * Float.ofInt designSize))
        if percent != 100 then
          printLn " "
          print s!" (this font is magnified {percent}%)"
        let widths ← found.widths.mapM fun width? =>
          width?.mapM fun width => return (width, ← pixelRound width)
        modify fun s => { s with
          fonts := s.fonts.push {
            number, name, checkSum, scaledSize, designSize, widths
            space := scaledSize / 6
            firstChar := found.firstChar } }
  if (← read).options.level == .errorsOnly then
    printLn " "

/-- Take in a font definition, once its number has been read. -/
private def defineFont (number : Int) : M Unit := do
  let { options, .. } ← read
  let checkSum ← signedQuad
  let scaledSize ← signedQuad
  let designSize ← signedQuad
  let { fonts, conv, trueConv, showing, inPostamble, .. } ← get
  let scaled :=
    if scaledSize ≤ 0 || designSize ≤ 0 then 1000
    else Pascal.round (1000.0 * conv * Float.ofInt scaledSize / (trueConv * Float.ofInt designSize))
  let nameLength := (← getByte) + (← getByte)
  print (if showing then ": " else s!"Font {number}: ")
  if nameLength == 0 then
    print "null font name!"
  let mut name := ByteArray.empty
  for _ in [0:nameLength] do
    name := name.push (← getByte).toUInt8
  print (displayBytes name)
  if !showing && scaled != 1000 then
    print s!" scaled {scaled}"
  let old? := fonts.find? (·.number == number)
  let isFirstPass := (options.level == .theWorks) == inPostamble
  if isFirstPass && old?.isSome then
    printLn "---this font was already defined!"
  if !isFirstPass && old?.isNone then
    printLn "---this font wasn't loaded before!"
  match old? with
  | none => loadFont number name checkSum scaledSize designSize
  | some old =>
    if old.checkSum != checkSum then
      printLn "---check sum doesn't match previous definition!"
    if old.scaledSize != scaledSize then
      printLn "---scaled size doesn't match previous definition!"
    if old.designSize != designSize then
      printLn "---design size doesn't match previous definition!"
    if old.name != name then
      printLn "---font name doesn't match previous definition!"

private def curFontName : M String := do
  let s ← get
  return match s.curFont with
    | none => "UNDEFINED!"
    | some index => displayBytes s.fonts[index]!.name

private def curFontSpace : M Int := do
  let s ← get
  return (s.curFont.map (s.fonts[·]!.space)).getD 0

/-! ## Showing commands -/

private def flushText : M Unit := do
  let { text, .. } ← get
  if text != "" then
    if (← read).options.level != .errorsOnly then
      printLn s!"[{text}]"
    modify fun s => { s with text := "" }

/-- The most characters to show between brackets. -/
private def maxTextLength : Nat := 77

private def outText (c : Char) : M Unit := do
  if (← get).text.length == maxTextLength then
    flushText
  modify fun s => { s with text := s.text.push c }

/-- The command that starts at byte `loc`, and what it means for the listing. -/
private structure Shown where
  loc : Nat

private def Shown.show (self : Shown) (text : String) : M Unit := do
  flushText
  modify fun s => { s with showing := true }
  print s!"{self.loc}: {text}"

private def Shown.major (self : Shown) (text : String) : M Unit := do
  if (← read).options.level != .errorsOnly then
    self.show text

/-- Show a command that also goes into the text between brackets. -/
private def Shown.minor (self : Shown) (text : String) : M Unit := do
  if (← read).options.level.toNat > Level.terse.toNat then
    modify fun s => { s with showing := true }
    print s!"{self.loc}: {text}"

private def Shown.error (self : Shown) (text : String) : M Unit := do
  if (← get).showing then
    print s!" {text}"
  else
    self.show text

/-- Is there more to say about the current command than its name? -/
private def showsDetails : M Bool :=
  return (← get).showing && (← read).options.level.toNat > Level.mnemonics.toNat

/-! ## Motion -/

private def infinity : Int := 2 ^ 31 - 1

/-- The most pixels by which a rounded position may be off. -/
private def maxDrift : Int := 2

/-- Keep `start + amount` within the range of a four-byte number. -/
private def limitMotion (self : Shown) (start amount : Int) : M Int := do
  let limited :=
    if start > 0 && amount > 0 then min amount (infinity - start)
    else if start < 0 && amount < 0 then max amount (-start - infinity)
    else amount
  if limited != amount then
    self.error s!"arithmetic overflow! parameter changed from {amount} to {limited}"
  return limited

private def limitDrift (exact rounded : Int) : Int :=
  max (exact - maxDrift) (min rounded (exact + maxDrift))

private def showMotion (name : String) (start amount pixels : Int) : M Unit := do
  if ← showsDetails then
    let plus := if amount ≥ 0 then "+" else ""
    print s!" {name}:={start}{plus}{amount}={start + amount}, {name}{name}:={pixels}"

private def moveRight (self : Shown) (amount : Int) : M Unit := do
  let { h, .. } := (← get).position
  let amount ← limitMotion self h amount
  let hh := limitDrift (← pixelRound (h + amount)) (← get).position.hh
  modify fun s => { s with position := { s.position with h := h + amount, hh } }
  showMotion "h" h amount hh
  let distance : Int := (h + amount).natAbs
  let { maxH, maxHSoFar, .. } ← get
  if distance > maxHSoFar then
    if distance > maxH + 99 then
      self.error s!"warning: |h|>{maxH}!"
      modify fun s => { s with maxH := distance }
    modify fun s => { s with maxHSoFar := distance }

private def moveDown (self : Shown) (amount : Int) : M Unit := do
  let { v, .. } := (← get).position
  let amount ← limitMotion self v amount
  let vv := limitDrift (← pixelRound (v + amount)) (← get).position.vv
  modify fun s => { s with position := { s.position with v := v + amount, vv } }
  showMotion "v" v amount vv
  let distance : Int := (v + amount).natAbs
  let { maxV, maxVSoFar, .. } ← get
  if distance > maxVSoFar then
    if distance > maxV + 99 then
      self.error s!"warning: |v|>{maxV}!"
      modify fun s => { s with maxV := distance }
    modify fun s => { s with maxVSoFar := distance }

/-- A large motion ends a word, and is a chance to round the true position anew. -/
private def outSpace (self : Shown) (name : String) (bytes : Nat) (amount : Int) : M Unit := do
  let space ← curFontSpace
  let { h, hh, .. } := (← get).position
  let hh ←
    if amount ≥ space || amount ≤ -4 * space then
      outText ' '
      pixelRound (h + amount)
    else
      pure (hh + (← pixelRound amount))
  modify fun s => { s with position := { s.position with hh } }
  self.minor s!"{name}{bytes} {amount}"
  moveRight self amount

private def outVmove (self : Shown) (name : String) (bytes : Nat) (amount : Int) : M Unit := do
  let { v, vv, .. } := (← get).position
  let vv ←
    if amount.natAbs ≥ 5 * (← curFontSpace) then pixelRound (v + amount)
    else pure (vv + (← pixelRound amount))
  modify fun s => { s with position := { s.position with vv } }
  self.major s!"{name}{bytes} {amount}"
  moveDown self amount

/-! ## Characters, rules, and the rest -/

private def finishChar (self : Shown) (code : Int) (moves : Bool) : M Unit := do
  let code := (code % 256).toNat
  let s ← get
  let width? := do
    let font := s.fonts[← s.curFont]!
    guard (code ≥ font.firstChar)
    (← font.widths[code - font.firstChar]?)
  if width?.isNone then
    self.error s!"character {code} invalid in font "
    print (← curFontName)
    if s.curFont.isSome then
      print "!"
  if moves then
    let (width, pixels) := width?.getD (0, 0)
    modify fun s => { s with position := { s.position with hh := s.position.hh + pixels } }
    moveRight self width

/-- The height or width of a rule in pixels, always rounded up. -/
private def rulePixels (x : Int) : M Int := do
  let exact := (← get).conv * Float.ofInt x
  let whole := Pascal.trunc exact
  return if Float.ofInt whole < exact then whole + 1 else whole

private def finishRule (self : Shown) (height : Int) (moves : Bool) : M Unit := do
  let width ← signedQuad
  if (← get).showing then
    print s!" height {height}, width {width}"
    if ← showsDetails then
      if height ≤ 0 || width ≤ 0 then
        print " (invisible)"
      else
        print s!" ({← rulePixels height}x{← rulePixels width} pixels)"
  if moves then
    if ← showsDetails then
      printLn " "
    let pixels ← rulePixels width
    modify fun s => { s with position := { s.position with hh := s.position.hh + pixels } }
    moveRight self width

private def showState (level : Nat) : M Unit := do
  if ← showsDetails then
    let { h, v, w, x, y, z, hh, vv } := (← get).position
    printLn " "
    print s!"level {level}:(h={h},v={v},w={w},x={x},y={y},z={z},hh={hh},vv={vv})"

private def doPush (self : Shown) : M Unit := do
  self.major "push"
  let { stack, maxStack, maxStackSoFar, .. } ← get
  if stack.size == maxStackSoFar then
    modify fun s => { s with maxStackSoFar := s.stack.size + 1 }
    if maxStack == some stack.size then
      self.error "deeper than claimed in postamble!"
  modify fun s => { s with stack := s.stack.push s.position }
  showState stack.size

private def doPop (self : Shown) : M Unit := do
  self.major "pop"
  match (← get).stack.back? with
  | none => self.error "(illegal at level zero)!"
  | some position => modify fun s => { s with position, stack := s.stack.pop }
  showState (← get).stack.size

private def changeFont (self : Shown) (number : Int) : M Unit := do
  let curFont := (← get).fonts.findIdx? (·.number == number)
  modify fun s => { s with curFont }
  if curFont.isNone then
    self.error s!"invalid font selection: font {number} was never defined!"
  if ← showsDetails then
    print s!" current font is {← curFontName}"

/-- Shows a special as far as the file goes. The original makes up bytes for the rest, of which a damaged
length can ask for two billion. -/
private def doSpecial (self : Shown) (length : Int) : M Unit := do
  self.major "xxx '"
  if length < 0 then
    self.error "string of negative length!"
  let { dvi, .. } ← read
  let { curLoc, showing, .. } ← get
  let stop := min (curLoc + length.toNat) dvi.size
  let content := dvi.extract curLoc stop
  moveToByte stop
  if showing then
    print s!"{displayBytes content}'"
  if content.toList.any fun byte => byte < 0x20 || byte > 0x7e then
    self.error "non-ASCII character in xxx command!"

/-- Show a page whose `bop` has been read. The answer is `false` if the page is broken off. -/
private def doPage : M Bool := do
  modify fun s => { s with curFont := none, position := {}, stack := #[] }
  repeat
    let self : Shown := { loc := (← get).curLoc }
    modify fun s => { s with showing := false }
    let command ← getCommand
    if ← atEof then
      badDvi "the file ended prematurely"
    match command with
    | .setChar code =>
      if ' '.toNat < code && code ≤ '~'.toNat then
        outText (Char.ofNat code.toNat)
        self.minor s!"setchar{code}"
      else
        self.major s!"setchar{code}"
      finishChar self code (moves := true)
    | .set bytes code =>
      self.major s!"set{bytes} {code}"
      finishChar self code (moves := true)
    | .put bytes code =>
      self.major s!"put{bytes} {code}"
      finishChar self code (moves := false)
    | .setRule height =>
      self.major "setrule"
      finishRule self height (moves := true)
    | .putRule height =>
      self.major "putrule"
      finishRule self height (moves := false)
    | .nop => self.minor "nop"
    | .eop =>
      self.major "eop"
      let depth := (← get).stack.size
      if depth > 0 then
        self.error s!"stack not empty at end of page (level {depth})!"
      printLn " "
      return true
    | .push => doPush self
    | .pop => doPop self
    | .right bytes amount => outSpace self "right" bytes amount
    | .w bytes amount =>
      modify fun s => { s with position := { s.position with w := amount } }
      outSpace self "w" bytes amount
    | .x bytes amount =>
      modify fun s => { s with position := { s.position with x := amount } }
      outSpace self "x" bytes amount
    | .down bytes amount => outVmove self "down" bytes amount
    | .y bytes amount =>
      modify fun s => { s with position := { s.position with y := amount } }
      outVmove self "y" bytes amount
    | .z bytes amount =>
      modify fun s => { s with position := { s.position with z := amount } }
      outVmove self "z" bytes amount
    | .fntNum number =>
      self.major s!"fntnum{number}"
      changeFont self number
    | .fnt bytes number =>
      self.major s!"fnt{bytes} {number}"
      changeFont self number
    | .xxx length => doSpecial self length
    | .fntDef bytes number =>
      self.major s!"fntdef{bytes} {number}"
      defineFont number
    | .undefined opcode => self.error s!"undefined command {opcode}!"
    | .bop =>
      self.error "bop occurred before eop!"
      break
    | .pre =>
      self.error "preamble command within a page!"
      break
    | .post | .postPost =>
      self.error "postamble command within a page!"
      break
    if (← get).showing then
      printLn " "
  printLn "!"
  return false

/-! ## Skipping pages -/

private def startMatches : M Bool := do
  let { counts, .. } ← get
  let { startPage, .. } := (← read).options
  return (startPage.zip counts).all fun (wanted, count) => wanted.all (· == count)

private def getCounts : M Unit := do
  let counts ← (Array.range 10).mapM fun _ => signedQuad
  modify fun s => { s with counts }

/-- Read up to and including the next `bop`, or to the start of the postamble. -/
private def scanBop : M Unit := do
  let mut k := nop
  repeat
    if ← atEof then
      badDvi "the file ended prematurely"
    k ← getByte
    if fntDef1 ≤ k && k < pre then
      let bytes := k - fntDef1 + 1
      defineFont (← if bytes < 4 then Int.ofNat <$> getUnsigned bytes else signedQuad)
      k := nop
    if k != nop then break
  if k == post then
    modify fun s => { s with inPostamble := true }
  else
    let loc := (← get).curLoc - 1
    if k != bop then
      badDvi s!"byte {loc} is not bop"
    modify fun s => { s with pageCount := s.pageCount + 1 }
    getCounts
    let backpointer ← signedQuad
    let { curLoc, oldBackpointer, .. } ← get
    if backpointer != oldBackpointer then
      printLn s!"backpointer in byte {curLoc - 4} should be {oldBackpointer}!"
    modify fun s => { s with oldBackpointer := loc }

private def skipToEop : M Unit := do
  repeat
    if ← atEof then
      badDvi "the file ended prematurely"
    let loc := (← get).curLoc
    match ← getCommand with
    | .setRule _ | .putRule _ => discard signedQuad
    | .fntDef _ number =>
      defineFont number
      printLn " "
    | .xxx length => moveToByte (min ((← get).curLoc + length.toNat) (← read).dvi.size)
    | .bop | .pre | .post | .postPost | .undefined _ => badDvi s!"illegal command at byte {loc}"
    | .eop => break
    | _ => pure ()

/-- Pass over pages until the postamble, or until just after the `bop` of the first page to show. -/
private def skipPages (bopSeen : Bool) : M Unit := do
  modify fun s => { s with showing := false }
  let mut bopSeen := bopSeen
  repeat
    if !bopSeen then
      scanBop
      if (← get).inPostamble then break
      if !(← get).started && (← startMatches) then
        modify fun s => { s with started := true }
        break
    skipToEop
    bopSeen := false

/-! ## The postamble -/

/-- Read the postamble from just after the pointer that follows its `post` command. -/
private def readPostamble : M Unit := do
  let { options, dvi, .. } ← read
  let postLoc := (← get).curLoc - 5
  modify fun s => { s with showing := false }
  printLn s!"Postamble starts at byte {postLoc}."
  let { numerator, denominator, mag, .. } ← get
  if (← signedQuad) != numerator then
    printLn "numerator doesn't match the preamble!"
  if (← signedQuad) != denominator then
    printLn "denominator doesn't match the preamble!"
  if (← signedQuad) != mag && options.magnification == 0 then
    printLn "magnification doesn't match the preamble!"
  let maxV ← signedQuad
  let maxH ← signedQuad
  let maxStack ← getUnsigned 2
  let totalPages ← getUnsigned 2
  modify fun s => { s with maxV, maxH, maxStack, totalPages }
  printLn s!"maxv={maxV}, maxh={maxH}, maxstackdepth={maxStack}, totalpages={totalPages}"
  if options.level != .theWorks then
    let { maxVSoFar, maxHSoFar, maxStackSoFar, pageCount, .. } ← get
    if maxV + 99 < maxVSoFar then
      printLn s!"warning: observed maxv was {maxVSoFar}"
    if maxH + 99 < maxHSoFar then
      printLn s!"warning: observed maxh was {maxHSoFar}"
    if maxStack < maxStackSoFar then
      printLn s!"warning: observed maxstackdepth was {maxStackSoFar}"
    if pageCount != totalPages then
      printLn s!"there are really {pageCount} pages, not {totalPages}!"
  repeat
    let loc := (← get).curLoc
    match ← getCommand with
    | .fntDef _ number =>
      defineFont number
      printLn " "
    | .nop => pure ()
    | .postPost => break
    | _ =>
      moveToByte (max loc (min (loc + 1) dvi.size))
      printLn s!"byte {(← get).curLoc - 1} is not postpost!"
      break
  let pointer ← signedQuad
  if pointer != postLoc then
    printLn s!"bad postamble pointer in byte {(← get).curLoc - 4}!"
  let identification ← getByte
  let signatureLoc := (← get).curLoc
  if identification != idByte then
    printLn s!"identification in byte {signatureLoc - 1} should be {idByte}!"
  let signatureEnd := (dvi.findIdx? (· != 223) signatureLoc).getD dvi.size
  if signatureEnd + 1 < dvi.size then
    badDvi s!"signature in byte {signatureEnd} should be 223"
  if dvi.size < signatureLoc + 4 then
    printLn s!"not enough signature bytes at end of file ({dvi.size - signatureLoc})"

/-- Move to the postamble by working back from the end of the file. -/
private def findPostamble : M (Nat × Int) := do
  let { dvi, .. } ← read
  let size := dvi.size
  if size < 53 then
    badDvi s!"only {size} bytes long"
  let mut m := size - 4
  repeat
    if m == 0 then
      badDvi "all 223s"
    if dvi[m]! != 223 then break
    m := m - 1
  let identification := dvi[m]!.toNat
  if identification != idByte then
    badDvi s!"ID byte is {identification}"
  moveToByte (m - 4)
  let q ← signedQuad
  if q < 0 || q > (m : Int) - 34 then
    badDvi s!"post pointer {q} at byte {m - 4}"
  moveToByte q.toNat
  if (← getByte) != post then
    badDvi s!"byte {q} is not post"
  return (q.toNat, ← signedQuad)

/-- Follow the backpointers from the postamble to the first page to show. -/
private def findStartingPage (postLoc : Nat) (lastPage : Int) (afterPreamble : Nat) : M Unit := do
  let mut q := postLoc
  let mut p := lastPage
  if p < 0 then
    modify fun s => { s with inPostamble := true }
  else
    let mut start? : Option Nat := none
    while p ≥ 0 do
      if p > (q : Int) - 46 then
        badDvi s!"page link {p} after byte {q}"
      q := p.toNat
      moveToByte q
      if (← getByte) != bop then
        badDvi s!"byte {q} is not bop"
      modify fun s => { s with pageCount := s.pageCount + 1 }
      getCounts
      p ← signedQuad
      if ← startMatches then
        start? := some q
        modify fun s => { s with oldBackpointer := p }
    let some start := start?
      | printLn " starting page number could not be found!"
        throw {}
    moveToByte (if (← get).oldBackpointer < 0 then afterPreamble else start)
  let { pageCount, totalPages, .. } ← get
  if pageCount != totalPages then
    printLn s!"there are really {pageCount} pages, not {totalPages}!"

/-! ## The main program -/

private def printOptions : M Unit := do
  let { level, startPage, maxPages, resolution, magnification } := (← read).options
  printLn "Options selected:"
  let page := ".".intercalate (startPage.map fun count => (count.map toString).getD "*").toList
  printLn s!"  Starting page = {page} "
  printLn s!"  Maximum number of pages = {maxPages}"
  printLn s!"  Output level = {level.toNat} ({level.description})"
  printLn s!"  Resolution = {Pascal.showReal resolution 12 8} pixels per inch"
  if magnification > 0 then
    let factor := Pascal.showReal (Float.ofInt magnification / 1000) 8 3
    printLn s!"  New magnification factor = {factor}"

private def readPreamble : M Unit := do
  let { options, .. } ← read
  if (← getByte) != pre then
    badDvi "First byte isn't start of preamble!"
  if (← getByte) != idByte then
    printLn s!"identification in byte 1 should be {idByte}!"
  let numerator ← signedQuad
  let denominator ← signedQuad
  if numerator ≤ 0 then
    badDvi s!"numerator is {numerator}"
  if denominator ≤ 0 then
    badDvi s!"denominator is {denominator}"
  printLn s!"numerator/denominator={numerator}/{denominator}"
  let trueConv := (Float.ofInt numerator / 254000.0) * (options.resolution / Float.ofInt denominator)
  let fileMag ← signedQuad
  let mag := if options.magnification > 0 then options.magnification else fileMag
  if mag ≤ 0 then
    badDvi s!"magnification is {mag}"
  let conv := trueConv * (Float.ofInt mag / 1000.0)
  modify fun s => { s with
    numerator, denominator, mag, trueConv, conv
    tfmConv := (25400000.0 / Float.ofInt numerator) * (Float.ofInt denominator / 473628672.0) / 16.0 }
  printLn s!"magnification={mag}; {Pascal.showReal conv 16 8} pixels per DVI unit"
  let length ← getByte
  let mut comment := ""
  for _ in [0:length] do
    comment := comment.push (displayChar (← getByte).toUInt8)
  printLn s!"'{comment}'"

private def showPages : M Unit := do
  let { maxPages, startPage, .. } := (← read).options
  for _ in [0:maxPages] do
    let { curLoc, counts, .. } ← get
    let page := ".".intercalate ((counts.extract 0 startPage.size).map toString).toList
    printLn " "
    printLn s!"{curLoc - 45}: beginning of page {page} "
    unless ← doPage do
      badDvi "page ended unexpectedly"
    scanBop
    if (← get).inPostamble then break

private def translate : M Unit := do
  let { options, .. } ← read
  printLn banner
  printOptions
  readPreamble
  if options.level == .theWorks then
    let afterPreamble := (← get).curLoc
    let (postLoc, lastPage) ← findPostamble
    modify fun s => { s with inPostamble := true }
    readPostamble
    modify fun s => { s with inPostamble := false }
    findStartingPage postLoc lastPage afterPreamble
  if !(← get).inPostamble then
    skipPages false
  if !(← get).inPostamble then
    showPages
  if options.level != .theWorks then
    if !(← get).inPostamble then
      skipPages true
    let backpointer ← signedQuad
    let { curLoc, oldBackpointer, .. } ← get
    if backpointer != oldBackpointer then
      printLn s!"backpointer in byte {curLoc - 4} should be {oldBackpointer}!"
    readPostamble

end DviType

/--
Write a listing of a DVI file. `readTfm` gets the name of a font, without extension. The answer is
`false` if the file is so badly damaged that the listing is incomplete.
-/
def dviType (options : DviType.Options) (readTfm : String → IO (Option ByteArray)) (dvi : ByteArray)
    (write : String → IO Unit) : IO Bool := do
  let outcome ← (DviType.translate.run { options, dvi, readTfm, write }).run' {} |>.run
  return outcome.isOk

end Font

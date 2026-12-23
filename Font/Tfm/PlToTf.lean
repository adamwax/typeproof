import Font.Pascal
import Font.Tfm.LigatureLoop

/-!
PLtoTF, version 3.6: converts a property list to a TeX font metric file.

A port of Knuth's `pltotf.web`. Messages, error recovery, and output bytes follow the original.
Tables grow as needed, so the limits that remain are the ones the TFM format sets.
-/

namespace Font.PlToTf

def banner : String := "This is PLtoTF, Version 3.6"

/-- 1.0 as a `fix_word`, an integer with 20 bits of fraction. -/
private def unity : Int := 2 ^ 20

/-- The longest ligature program whose steps can all be addressed. -/
private def maxLigSteps : Nat := 32510

/-- The most kerns a ligature program can refer to. -/
private def maxKerns : Nat := 32767

private inductive Tag where
  | none
  | lig
  | list
  | ext
deriving BEq, Inhabited

private def Tag.toNat : Tag → Nat
  | .none => 0
  | .lig => 1
  | .list => 2
  | .ext => 3

private inductive Dimension where
  | width
  | height
  | depth
  | italic
deriving BEq

private inductive Piece where
  | top
  | mid
  | bot
  | rep

private inductive Property where
  | comment
  | checkSum
  | designSize
  | designUnits
  | codingScheme
  | family
  | face
  | sevenBitSafeFlag
  | header
  | fontDimen
  | ligTable
  | boundaryChar
  | character
  /-- A font parameter; 0 stands for `PARAMETER`, whose number follows as a value. -/
  | parameter (number : Nat)
  | dimension (which : Dimension)
  | nextLarger
  | varChar
  | piece (which : Piece)
  | label
  | stop
  | skip
  | krn
  | lig (op : Nat)

private def property? : String → Option Property
  | "CHECKSUM" => some .checkSum
  | "DESIGNSIZE" => some .designSize
  | "DESIGNUNITS" => some .designUnits
  | "CODINGSCHEME" => some .codingScheme
  | "FAMILY" => some .family
  | "FACE" => some .face
  | "SEVENBITSAFEFLAG" => some .sevenBitSafeFlag
  | "HEADER" => some .header
  | "FONTDIMEN" => some .fontDimen
  | "LIGTABLE" => some .ligTable
  | "BOUNDARYCHAR" => some .boundaryChar
  | "CHARACTER" => some .character
  | "PARAMETER" => some (.parameter 0)
  | "CHARWD" => some (.dimension .width)
  | "CHARHT" => some (.dimension .height)
  | "CHARDP" => some (.dimension .depth)
  | "CHARIC" => some (.dimension .italic)
  | "NEXTLARGER" => some .nextLarger
  | "VARCHAR" => some .varChar
  | "TOP" => some (.piece .top)
  | "MID" => some (.piece .mid)
  | "BOT" => some (.piece .bot)
  | "REP" | "EXT" => some (.piece .rep)
  | "COMMENT" => some .comment
  | "LABEL" => some .label
  | "STOP" => some .stop
  | "SKIP" => some .skip
  | "KRN" => some .krn
  | "LIG" => some (.lig 0)
  | "LIG/" => some (.lig 1)
  | "/LIG" => some (.lig 2)
  | "/LIG/" => some (.lig 3)
  | "LIG/>" => some (.lig 5)
  | "/LIG>" => some (.lig 6)
  | "/LIG/>" => some (.lig 7)
  | "/LIG/>>" => some (.lig 11)
  | "SLANT" => some (.parameter 1)
  | "SPACE" => some (.parameter 2)
  | "STRETCH" => some (.parameter 3)
  | "SHRINK" => some (.parameter 4)
  | "XHEIGHT" => some (.parameter 5)
  | "QUAD" => some (.parameter 6)
  | "EXTRASPACE" => some (.parameter 7)
  | "NUM1" | "DEFAULTRULETHICKNESS" => some (.parameter 8)
  | "NUM2" | "BIGOPSPACING1" => some (.parameter 9)
  | "NUM3" | "BIGOPSPACING2" => some (.parameter 10)
  | "DENOM1" | "BIGOPSPACING3" => some (.parameter 11)
  | "DENOM2" | "BIGOPSPACING4" => some (.parameter 12)
  | "SUP1" | "BIGOPSPACING5" => some (.parameter 13)
  | "SUP2" => some (.parameter 14)
  | "SUP3" => some (.parameter 15)
  | "SUB1" => some (.parameter 16)
  | "SUB2" => some (.parameter 17)
  | "SUPDROP" => some (.parameter 18)
  | "SUBDROP" => some (.parameter 19)
  | "DELIM1" => some (.parameter 20)
  | "DELIM2" => some (.parameter 21)
  | "AXISHEIGHT" => some (.parameter 22)
  | _ => none

/-- The length of the longest property name. -/
private def longestName : Nat := 20

/-- A step of the ligature/kerning program. -/
private structure Step where
  skip : Nat := 0
  next : Nat := 0
  op : Nat := 0
  remainder : Nat := 0
deriving Inhabited

/-- A `skip` this large ends a program. -/
private def stopFlag : Nat := 128

/-- An `op` this large marks a kern. -/
private def kernFlag : Nat := 128

private def unconditionalStop : Step := { skip := 255 }

private structure Recipe where
  top : Nat := 0
  mid : Nat := 0
  bot : Nat := 0
  rep : Nat := 0
deriving Inhabited

private def Recipe.get (recipe : Recipe) : Piece → Nat
  | .top => recipe.top
  | .mid => recipe.mid
  | .bot => recipe.bot
  | .rep => recipe.rep

private def Recipe.set (recipe : Recipe) (piece : Piece) (code : Nat) : Recipe :=
  match piece with
  | .top => { recipe with top := code }
  | .mid => { recipe with mid := code }
  | .bot => { recipe with bot := code }
  | .rep => { recipe with rep := code }

private structure Character where
  /-- The width is `none` for a character that is not in the font. -/
  width : Option Int := none
  height : Int := 0
  depth : Int := 0
  italic : Int := 0
  tag : Tag := .none
  remainder : Nat := 0
deriving Inhabited

private structure State where
  input : ByteArray
  /-- Where the unread part of `input` starts. -/
  position : Nat := 0
  /-- The part of the current line that error messages show. -/
  buffer : ByteArray := .empty
  /-- How much of `buffer` has been scanned. -/
  loc : Nat := 0
  leftLn : Bool := true
  rightLn : Bool := true
  inputHasEnded : Bool := false
  line : Nat := 0
  goodIndent : Nat := 0
  indent : Nat := 0
  level : Nat := 0
  curChar : Char := ' '
  charsOnLine : Nat := 0
  isVerbose : Bool
  transcript : String := ""
  hasErrors : Bool := false
  header : ByteArray
  checkSumSpecified : Bool := false
  designSize : Int := 10 * unity
  designUnits : Int := unity
  sevenBitSafeFlag : Bool := false
  steps : Array Step := #[]
  /-- The program needs at least this many steps to cover its labels and skips. -/
  minSteps : Nat := 0
  stepEnded : Bool := false
  kerns : Array Int := #[]
  recipes : Array Recipe := #[]
  params : Array Int := #[]
  boundaryChar : Option Nat := none
  boundaryLabel : Option Nat := none
  characters : Array Character := .replicate 256 {}
  /-- Every value given for each dimension, in increasing order. -/
  widths : Array Int := #[]
  heights : Array Int := #[]
  depths : Array Int := #[]
  italics : Array Int := #[]
  sevenUnsafe : Bool := false
  tfm : ByteArray := .empty

private abbrev M := StateM State

private def print (text : String) : M Unit :=
  modify fun s => { s with transcript := s.transcript ++ text }

/-- Say something that only those who want to follow the program's progress should see. -/
private def report (text : String) : M Unit := do
  if (← get).isVerbose then
    print text

private def printLn (text : String) : M Unit := do
  print text
  print "\n"

private def octal (code : Nat) : String :=
  s!"'{code / 64}{code / 8 % 8}{code % 8}"

/-! ## Reading lines -/

/-- Stands for a character that may appear only in comments. -/
private def invalidCode : Char := '\x7f'

private def decode (byte : UInt8) : Char :=
  if 0x20 ≤ byte && byte ≤ 0x7e then Char.ofNat byte.toNat else invalidCode

private def showErrorContext : M Unit := do
  let { buffer, loc, leftLn, rightLn, line, .. } ← get
  let text (start stop : Nat) : String :=
    (buffer.extract start stop).foldl (fun text byte => text.push (Char.ofNat byte.toNat)) ""
  printLn s!" (line {line})."
  unless leftLn do print "..."
  printLn (text 0 loc ++ " ")
  unless leftLn do print "   "
  print ("".pushn ' ' loc)
  print (text loc buffer.size)
  printLn (if rightLn then " " else "...")
  modify fun s => { s with charsOnLine := 0 }

private def errPrint (message : String) : M Unit := do
  modify fun s => { s with hasErrors := true }
  if (← get).charsOnLine > 0 then
    printLn " "
  print message
  showErrorContext

private def atLineEnd (input : ByteArray) (position : Nat) : Bool :=
  match input[position]? with
  | some byte => byte == 10 || byte == 13
  | none => true

/-- The position after the end of the line that `position` is in. -/
private def nextLine (input : ByteArray) (position : Nat) : Nat := Id.run do
  let mut position := position
  while !atLineEnd input position do
    position := position + 1
  if input[position]? == some 13 && input[position + 1]? == some 10 then
    return position + 2
  return min (position + 1) input.size

/-- How much of a line error messages show at once. -/
private def bufferSize : Nat := 60

private def badIndent (message : String) : M Unit := do
  if (← get).goodIndent ≥ 10 then
    errPrint message
  modify fun s => { s with goodIndent := 0, indent := 0 }

/-- Skip leading blanks and learn from them how the author indents. -/
private def checkIndentation : M Unit := do
  let { buffer, level, indent, .. } ← get
  let mut loc := 0
  while loc < buffer.size && buffer[loc]! == 0x20 do
    loc := loc + 1
  modify fun s => { s with loc }
  if loc < buffer.size then
    if level == 0 then
      if loc == 0 then
        modify fun s => { s with goodIndent := s.goodIndent + 1 }
      else
        badIndent "Warning: Indented line occurred at level zero"
    else if indent == 0 then
      if loc % level == 0 then
        modify fun s => { s with indent := loc / level, goodIndent := 1 }
      else
        modify fun s => { s with goodIndent := 0 }
    else if indent * level == loc then
      modify fun s => { s with goodIndent := s.goodIndent + 1 }
    else
      badIndent s!"Warning: Inconsistent indentation; you are at parenthesis level {level}"

/-- An endless supply of right parentheses follows the input, to close whatever is open. -/
private def fillBuffer : M Unit := do
  modify fun s => { s with leftLn := s.rightLn, loc := 0 }
  if (← get).leftLn then
    modify fun s => { s with
      position := if s.line > 0 then nextLine s.input s.position else s.position
      line := s.line + 1 }
  let { input, position, leftLn, .. } ← get
  if position ≥ input.size then
    modify fun s => { s with buffer := ")".toUTF8, rightLn := false, inputHasEnded := true }
  else
    let mut stop := position
    let mut buffer := ByteArray.empty
    while stop < position + bufferSize - 2 && !atLineEnd input stop do
      let byte := input[stop]!
      buffer := buffer.push (if byte == 9 then 0x20 else byte)
      stop := stop + 1
    let rightLn := atLineEnd input stop
    if rightLn then
      buffer := buffer.push 0x20
    modify fun s => { s with position := stop, buffer, rightLn }
    if leftLn then
      checkIndentation

/-! ## Scanning -/

private def isParen (c : Char) : Bool :=
  c == '(' || c == ')'

/-- Set `curChar` to the next character of a name, or to a blank if the name has ended. -/
private def getKeywordChar : M Unit := do
  repeat
    let s ← get
    if s.loc < s.buffer.size || s.rightLn then break
    fillBuffer
  modify fun s =>
    if h : s.loc < s.buffer.size then
      let c := (decode s.buffer[s.loc]).toUpper
      if c.isDigit || c.isUpper || c == '/' || c == '>' then
        { s with curChar := c, loc := s.loc + 1 }
      else
        { s with curChar := ' ' }
    else
      { s with curChar := ' ' }

/-- Set `curChar` to the next character, in upper case. A parenthesis stays unread. -/
private def getNext : M Unit := do
  repeat
    let s ← get
    if s.loc < s.buffer.size then break
    fillBuffer
  modify fun s => { s with curChar := (decode s.buffer[s.loc]!).toUpper, loc := s.loc + 1 }
  let c := (← get).curChar
  if c == invalidCode then
    errPrint "Illegal character in the file"
    modify fun s => { s with curChar := '?' }
  else if isParen c then
    modify fun s => { s with loc := s.loc - 1 }

/-- Undo the effect of `getNext`. -/
private def backUp : M Unit :=
  modify fun s => if isParen s.curChar then s else { s with loc := s.loc - 1 }

private def skipBlanks : M Unit := do
  while (← get).curChar == ' ' do
    getNext

/-- Move to the next character that is not blank, always reading at least one. -/
private def getNextNonblank : M Unit := do
  getNext
  skipBlanks

/-- Skip past the right parenthesis that closes the current item. -/
private def skipToEndOfItem : M Unit := do
  let level := (← get).level
  while (← get).level ≥ level do
    repeat
      let s ← get
      if s.loc < s.buffer.size then break
      fillBuffer
    modify fun s =>
      let byte := s.buffer[s.loc]!
      { s with
        loc := s.loc + 1
        level := if byte == 0x29 then s.level - 1 else if byte == 0x28 then s.level + 1 else s.level }
  if (← get).inputHasEnded then
    errPrint "File ended unexpectedly: No closing \")\""
  modify fun s => { s with curChar := ' ' }

private def skipToParen : M Unit := do
  repeat
    getNext
    if isParen (← get).curChar then break

private def skipError (message : String) : M Unit := do
  errPrint message
  skipToParen

private def flushError (message : String) : M Unit := do
  errPrint message
  skipToEndOfItem

private def finishTheProperty : M Unit := do
  skipBlanks
  if (← get).curChar != ')' then
    errPrint "Junk after property value will be ignored"
  skipToEndOfItem

/-- Step back so that the list's right parenthesis can be read again by `finishTheProperty`. -/
private def finishInnerPropertyList : M Unit :=
  modify fun s => { s with loc := s.loc - 1, level := s.level + 1, curChar := ')' }

/-- Read the name after a left parenthesis. Unknown names count as comments. -/
private def getName : M Property := do
  modify fun s => { s with loc := s.loc + 1, level := s.level + 1, curChar := ' ' }
  skipBlanks
  backUp
  getKeywordChar
  let mut name := ""
  while (← get).curChar != ' ' do
    if name.length ≤ longestName then
      name := name.push (← get).curChar
    getKeywordChar
  match property? name with
  | some property => return property
  | none =>
    errPrint "Sorry, I don't know that property name"
    return .comment

/-! ## Scanning numbers -/

private def digit? (radix : Nat) (c : Char) : Option Nat :=
  let value? :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  value?.filter (· < radix)

private def getSmallNumber (radix : Nat) (tooLarge : String) : M Nat := do
  let mut acc := 0
  repeat
    let some digit := digit? radix (← get).curChar | break
    acc := acc * radix + digit
    if acc > 255 then
      skipError tooLarge
      acc := 0
      modify fun s => { s with curChar := ' ' }
    else
      getNext
  backUp
  return acc

private def getFaceCode : M Nat := do
  let mut acc := match (← get).curChar with
    | 'M' => 0
    | 'B' => 2
    | 'L' => 4
    | _ => 18
  getNext
  acc := match (← get).curChar with
    | 'R' => acc
    | 'I' => acc + 1
    | _ => 18
  getNext
  acc := match (← get).curChar with
    | 'R' => acc
    | 'C' => acc + 6
    | 'E' => acc + 12
    | _ => 18
  if acc ≥ 18 then
    skipError "Illegal face code, I changed it to MRR"
    return 0
  return acc

private def getByte : M Nat := do
  getNextNonblank
  let kind := (← get).curChar
  getNextNonblank
  let acc ← match kind with
    | 'C' =>
      let s ← get
      if '!' ≤ s.curChar && s.curChar ≤ '~' && !isParen s.curChar then
        pure (decode s.buffer[s.loc - 1]!).toNat
      else
        skipError "\"C\" value must be standard ASCII and not a paren"
        pure 0
    | 'D' => getSmallNumber 10 "This value shouldn't exceed 255"
    | 'O' => getSmallNumber 8 "This value shouldn't exceed '377"
    | 'H' => getSmallNumber 16 "This value shouldn't exceed \"FF"
    | 'F' => getFaceCode
    | _ =>
      skipError "You need \"C\" or \"D\" or \"O\" or \"H\" or \"F\" here"
      pure 0
  modify fun s => { s with curChar := ' ' }
  return acc

private def getFourBytes : M Nat := do
  getNextNonblank
  let radix? : Option Nat := match (← get).curChar with
    | 'H' => some 16
    | 'O' => some 8
    | _ => none
  let some radix := radix?
    | skipError "An octal (\"O\") or hex (\"H\") value is needed here"
      return 0
  let mut acc := 0
  getNextNonblank
  repeat
    let some digit := digit? 16 (← get).curChar | break
    if acc * radix ≥ 2 ^ 32 then
      acc := 0
      skipError <|
        if radix == 8 then "Sorry, the maximum octal value is O 37777777777"
        else "Sorry, the maximum hex value is H FFFFFFFF"
    else if digit ≥ radix then
      skipError "Illegal digit"
    else
      acc := acc * radix + digit
      getNext
  return acc

/-- Read the digits after a decimal point and round them to a `fix_word`. -/
private def getFraction : M Int := do
  let mut digits : Array Nat := #[]
  getNext
  repeat
    let some digit := digit? 10 (← get).curChar | break
    if digits.size < 7 then
      digits := digits.push digit
    getNext
  let doubled := digits.foldr (fun digit acc => 2 ^ 21 * digit + acc / 10) 0
  return ((doubled + 10) / 20 : Nat)

/-- Read a real number as a `fix_word`. -/
private def getFix : M Int := do
  let tooLarge := "Real constants must be less than 2048"
  getNextNonblank
  unless (← get).curChar == 'R' || (← get).curChar == 'D' do
    skipError "An \"R\" or \"D\" value is needed here"
    return 0
  let mut negative := false
  repeat
    getNext
    let c := (← get).curChar
    if c == '-' then
      negative := !negative
    else if c != ' ' && c != '+' then
      break
  let mut whole := 0
  repeat
    let some digit := digit? 10 (← get).curChar | break
    whole := whole * 10 + digit
    if whole ≥ 2048 then
      skipError tooLarge
      whole := 0
      modify fun s => { s with curChar := ' ' }
    else
      getNext
  let mut acc : Int := 0
  if (← get).curChar == '.' then
    acc ← getFraction
  if acc ≥ unity && whole == 2047 then
    skipError tooLarge
  else
    acc := whole * unity + acc
  return if negative then -acc else acc

/-! ## Storing property values -/

private def checkSumLoc : Nat := 0
private def designSizeLoc : Nat := 4
private def codingSchemeLoc : Nat := 8
private def familyLoc : Nat := 48
private def sevenFlagLoc : Nat := 68
private def faceLoc : Nat := 71

/-- The first header word that has no name of its own. -/
private def firstUnnamedHeader : Nat := 18

private def setHeader (index value : Nat) : M Unit :=
  modify fun s => { s with header := s.header.set! index value.toUInt8 }

private def initialHeader : ByteArray :=
  let string (text : String) (size : Nat) : ByteArray :=
    ByteArray.mk (#[text.length.toUInt8] ++ text.toUTF8.data ++ .replicate (size - 1 - text.length) 0)
  ByteArray.mk (.replicate codingSchemeLoc 0) ++ string "UNSPECIFIED" 40 ++ string "UNSPECIFIED" 20
    ++ ByteArray.mk (.replicate 4 0)

private def insertSorted (values : Array Int) (value : Int) : Array Int :=
  match values.findIdx? (value ≤ ·) with
  | none => values.push value
  | some i => if values[i]! == value then values else values.insertIdx! i value

private def setWidth (c : Nat) (value : Int) : M Unit :=
  modify fun s => { s with
    widths := insertSorted s.widths value
    characters := s.characters.modify c ({ · with width := some value }) }

private def setDimension (c : Nat) (which : Dimension) (value : Int) : M Unit :=
  let record (values : Array Int) := if value == 0 then values else insertSorted values value
  match which with
  | .width => setWidth c value
  | .height => modify fun s => { s with
      heights := record s.heights
      characters := s.characters.modify c ({ · with height := value }) }
  | .depth => modify fun s => { s with
      depths := record s.depths
      characters := s.characters.modify c ({ · with depth := value }) }
  | .italic => modify fun s => { s with
      italics := record s.italics
      characters := s.characters.modify c ({ · with italic := value }) }

private def setTag (c : Nat) (tag : Tag) (remainder : Nat) : M Unit :=
  modify fun s => { s with characters := s.characters.modify c ({ · with tag, remainder }) }

private def readFourBytes (loc : Nat) : M Unit := do
  let value ← getFourBytes
  for i in [0:4] do
    setHeader (loc + i) (value / 256 ^ (3 - i))

/-- Read a string into `size` bytes of the header, of which the first tells its length. -/
private def readBcpl (loc size : Nat) : M Unit := do
  let mut text := ByteArray.empty
  let mut tooLong := false
  skipBlanks
  repeat
    let c := (← get).curChar
    if isParen c then break
    if text.size < size - 1 then
      text := text.push c.toUInt8
    else
      tooLong := true
    getNext
  if tooLong then
    errPrint s!"String is too long; its first {size - 1} characters will be kept"
  setHeader loc text.size
  for i in [0:size - 1] do
    setHeader (loc + 1 + i) (text[i]?.getD 0).toNat

private def readSevenBitSafeFlag : M Unit := do
  skipBlanks
  match (← get).curChar with
  | 'T' => modify fun s => { s with sevenBitSafeFlag := true }
  | 'F' => modify fun s => { s with sevenBitSafeFlag := false }
  | _ => errPrint "The flag value should be \"TRUE\" or \"FALSE\""
  skipToParen

private def readHeader : M Unit := do
  let index ← getByte
  if index < firstUnnamedHeader then
    skipError "HEADER indices should be 18 or more"
  else
    modify fun s => { s with
      header := s.header ++ ByteArray.mk (.replicate (4 * index + 4 - s.header.size) 0) }
    readFourBytes (4 * index)

private def junkError : M Unit := do
  errPrint "There's junk here that is not in parentheses"
  skipToParen

/-- Read the elements of a property list whose own left parenthesis is at `level`. -/
@[specialize] private def readPropertyList (level : Nat) (element : Property → M Unit) : M Unit := do
  while (← get).level == level do
    skipBlanks
    match (← get).curChar with
    | '(' =>
      match ← getName with
      | .comment => skipToEndOfItem
      | property => element property
    | ')' => skipToEndOfItem
    | _ => junkError
  finishInnerPropertyList

private def readParameter (property : Property) : M Unit := do
  let .parameter number := property
    | flushError "This property name doesn't belong in a FONTDIMEN list"
  let number ← if number == 0 then getByte else pure number
  if number == 0 then
    flushError "PARAMETER index must not be zero"
  else
    modify fun s => { s with params := s.params ++ .replicate (number - s.params.size) 0 }
    let value ← getFix
    modify fun s => { s with params := s.params.set! (number - 1) value }
    finishTheProperty

/-- Complain if the character already has a program, a successor, or a recipe. -/
private def checkTag (c : Nat) : M Unit := do
  match (← get).characters[c]!.tag with
  | .none => return
  | .lig => errPrint "This character already appeared in a LIGTABLE LABEL"
  | .list => errPrint "This character already has a NEXTLARGER spec"
  | .ext => errPrint "This character already has a VARCHAR spec"

private def readLabel : M Unit := do
  let here := (← get).steps.size
  skipBlanks
  if (← get).curChar == 'B' then
    modify fun s => { s with boundaryLabel := some here }
    skipToParen
  else
    backUp
    let c ← getByte
    checkTag c
    setTag c .lig here
  modify fun s => { s with minSteps := max s.minSteps (here + 1), stepEnded := false }

private def setLastSkip (skip : Nat) : M Unit :=
  modify fun s => { s with steps := s.steps.modify (s.steps.size - 1) ({ · with skip }) }

private def readStop : M Unit := do
  if (← get).stepEnded then
    setLastSkip stopFlag
    modify fun s => { s with stepEnded := false }
  else
    errPrint "STOP must follow LIG or KRN"

private def ligTableTooLong : M Unit :=
  errPrint "Sorry, LIGTABLE too long for me to handle"

private def readSkip : M Unit := do
  if (← get).stepEnded then
    let count ← getByte
    let target := (← get).steps.size + count
    if count ≥ 128 then
      errPrint "Maximum SKIP amount is 127"
    else if target ≥ maxLigSteps then
      ligTableTooLong
    else
      setLastSkip count
      modify fun s => { s with minSteps := max s.minSteps (target + 1) }
    modify fun s => { s with stepEnded := false }
  else
    errPrint "SKIP must follow LIG or KRN"

private def addStep (step : Step) : M Unit := do
  if (← get).steps.size ≥ maxLigSteps - 1 then
    ligTableTooLong
  else
    modify fun s => { s with steps := s.steps.push step }
  modify fun s => { s with stepEnded := true }

private def readLig (op : Nat) : M Unit := do
  let next ← getByte
  let remainder ← getByte
  addStep { next, op, remainder }

private def readKern : M Unit := do
  let next ← getByte
  let amount ← getFix
  let kerns := (← get).kerns
  let index ← match kerns.idxOf? amount with
    | some index => pure index
    | none =>
      if kerns.size < maxKerns then
        modify fun s => { s with kerns := s.kerns.push amount }
        pure kerns.size
      else
        errPrint "Sorry, too many different kerns for me to handle"
        pure (kerns.size - 1)
  addStep { next, op := kernFlag + index / 256, remainder := index % 256 }

private def readLigTableEntry (property : Property) : M Unit := do
  match property with
  | .label => readLabel
  | .stop => readStop
  | .skip => readSkip
  | .krn => readKern
  | .lig op => readLig op
  | _ => return ← flushError "This property name doesn't belong in a LIGTABLE list"
  finishTheProperty

private def readRecipe (c : Nat) : M Unit := do
  let index := (← get).recipes.size
  if index == 256 then
    errPrint "At most 256 VARCHAR specs are allowed"
  else
    checkTag c
    setTag c .ext index
    modify fun s => { s with recipes := s.recipes.push {} }
    readPropertyList 2 fun property => do
      let .piece which := property
        | flushError "This property name doesn't belong in a VARCHAR list"
      let code ← getByte
      modify fun s => { s with recipes := s.recipes.modify index (·.set which code) }
      finishTheProperty

private def readCharacterProperty (c : Nat) (property : Property) : M Unit := do
  match property with
  | .dimension which => setDimension c which (← getFix)
  | .nextLarger =>
    checkTag c
    setTag c .list (← getByte)
  | .varChar => readRecipe c
  | _ => return ← flushError "This property name doesn't belong in a CHARACTER list"
  finishTheProperty

/-- Print a character code as a progress report, up to eight to a line. -/
private def reportProgress (c : Nat) : M Unit := do
  let { charsOnLine, isVerbose, .. } ← get
  unless isVerbose do return
  if charsOnLine == 8 then
    report " \n"
    modify fun s => { s with charsOnLine := 1 }
  else
    if charsOnLine > 0 then
      report " "
    modify fun s => { s with charsOnLine := s.charsOnLine + 1 }
  report (octal c)

private def readCharacter : M Unit := do
  let c ← getByte
  reportProgress c
  readPropertyList 1 (readCharacterProperty c)
  if (← get).characters[c]!.width.isNone then
    setWidth c 0

private def readFontProperty : M Unit := do
  match ← getName with
  | .comment => return ← skipToEndOfItem
  | .checkSum =>
    modify fun s => { s with checkSumSpecified := true }
    readFourBytes checkSumLoc
  | .designSize =>
    let size ← getFix
    if size < unity then
      errPrint "The design size must be at least 1"
    else
      modify fun s => { s with designSize := size }
  | .designUnits =>
    let units ← getFix
    if units ≤ 0 then
      errPrint "The number of units per design size must be positive"
    else
      modify fun s => { s with designUnits := units }
  | .codingScheme => readBcpl codingSchemeLoc 40
  | .family => readBcpl familyLoc 20
  | .face => setHeader faceLoc (← getByte)
  | .sevenBitSafeFlag => readSevenBitSafeFlag
  | .header => readHeader
  | .fontDimen => readPropertyList 1 readParameter
  | .ligTable =>
    modify fun s => { s with stepEnded := false }
    readPropertyList 1 readLigTableEntry
  | .boundaryChar =>
    let c ← getByte
    modify fun s => { s with boundaryChar := some c }
  | .character => readCharacter
  | _ => return ← flushError "This property name doesn't belong on the outer level"
  finishTheProperty

private def readInput : M Unit := do
  repeat
    skipBlanks
    let s ← get
    if s.curChar == '(' then
      readFontProperty
    else if s.curChar == ')' && !s.inputHasEnded then
      errPrint "Extra right parenthesis"
      modify fun s => { s with loc := s.loc + 1, curChar := ' ' }
    else if !s.inputHasEnded then
      junkError
    if (← get).inputHasEnded then break
  report ".\n"

/-! ## Checking -/

private def exists? (c : Nat) : M Bool :=
  return (← get).characters[c]!.width.isSome

/-- Bring a character into being if `c` refers to it and the property list left it out. -/
private def checkExistence (c generated : Nat) (role : String) : M Unit := do
  unless ← exists? generated do
    setWidth generated 0
    printLn s!"{role} {octal c} had no CHARACTER spec."

private def checkExistenceAndSafety (c generated : Nat) (role : String) : M Unit := do
  if generated ≥ 128 && c < 128 then
    modify fun s => { s with sevenUnsafe := true }
  checkExistence c generated role

/-- Make sure that the last step of the program ends it. -/
private def closeLigatureProgram : M Unit :=
  modify fun s =>
    let steps := if s.boundaryLabel.isSome then s.steps.push unconditionalStop else s.steps
    let steps := steps ++ .replicate (s.minSteps - steps.size) unconditionalStop
    { s with steps := steps.modify (steps.size - 1) fun step =>
        if step.skip == 0 then { step with skip := stopFlag } else step }

private def checkLigatureProgram (pairs : LigatureLoop.Pairs) (c start : Nat) :
    M LigatureLoop.Pairs := do
  let { steps, boundaryChar, .. } ← get
  let isBoundary (code : Nat) := boundaryChar == some code
  let mut pairs := pairs
  let mut i := start
  repeat
    let step := steps[i]?.getD {}
    let (isNew, extended) := pairs.insert c step.next step.op step.remainder
    pairs := extended
    if isNew then
      if step.op < kernFlag then
        unless isBoundary step.next do
          checkExistence c step.next "LIG character examined by"
        checkExistence c step.remainder "LIG character generated by"
        if step.remainder ≥ 128 && (c < 128 || c == LigatureLoop.leftBoundary)
            && (step.next < 128 || isBoundary step.next) then
          modify fun s => { s with sevenUnsafe := true }
      else
        unless isBoundary step.next do
          checkExistence c step.next "KRN character examined by"
    i := if step.skip ≥ stopFlag then steps.size else i + 1 + step.skip
    if i ≥ steps.size then break
  return pairs

/-- Check every character that `c` can lead to. -/
private def checkCharacter (pairs : LigatureLoop.Pairs) (c : Nat) : M LigatureLoop.Pairs := do
  let { tag, remainder, .. } := (← get).characters[c]!
  match tag with
  | .none => return pairs
  | .lig => checkLigatureProgram pairs c remainder
  | .list =>
    checkExistenceAndSafety c remainder "The character NEXTLARGER than"
    return pairs
  | .ext =>
    let recipe := (← get).recipes[remainder]!
    if recipe.top > 0 then
      checkExistenceAndSafety c recipe.top "TOP piece of character"
    if recipe.mid > 0 then
      checkExistenceAndSafety c recipe.mid "MID piece of character"
    if recipe.bot > 0 then
      checkExistenceAndSafety c recipe.bot "BOT piece of character"
    checkExistenceAndSafety c recipe.rep "REP piece of character"
    return pairs

private def clearLigatures : M Unit :=
  modify fun s => { s with
    steps := #[]
    boundaryChar := none
    boundaryLabel := none
    characters := s.characters.map fun character =>
      if character.tag == .lig then { character with tag := .none, remainder := 0 } else character }

private def reportUnused (what : String) (c : Nat) : M Unit := do
  unless ← exists? 0 do
    setWidth 0 0
  printLn s!"Unused {what} refers to nonexistent character {octal c}!"

/-- Remove references to missing characters from steps and recipes that nothing uses. -/
private def doubleCheck : M Unit := do
  for i in [0:(← get).steps.size] do
    let step := (← get).steps[i]!
    let isKern := step.op ≥ kernFlag
    if isKern || step.skip < 255 then
      let what := if isKern then "KRN step" else "LIG step"
      unless (← exists? step.next) || (← get).boundaryChar == some step.next do
        modify fun s => { s with steps := s.steps.modify i ({ · with next := 0 }) }
        reportUnused what step.next
      unless isKern || (← exists? step.remainder) || (← get).boundaryChar == some step.remainder do
        modify fun s => { s with steps := s.steps.modify i ({ · with remainder := 0 }) }
        reportUnused what step.remainder
  for i in [0:(← get).recipes.size] do
    for (piece, what, isRequired) in
        [(Piece.top, "VARCHAR TOP", false), (.mid, "VARCHAR MID", false),
         (.bot, "VARCHAR BOT", false), (.rep, "VARCHAR REP", true)] do
      let code := (← get).recipes[i]!.get piece
      if (code > 0 || isRequired) && !(← exists? code) then
        modify fun s => { s with recipes := s.recipes.modify i (·.set piece 0) }
        reportUnused what code

/-- Break any cycle of successors at its largest character. -/
private def breakCycles : M Unit := do
  for c in [0:256] do
    let { characters, .. } ← get
    if characters[c]!.tag == .list then
      let mut next := characters[c]!.remainder
      while next < c && characters[next]!.tag == .list do
        next := characters[next]!.remainder
      if next == c then
        setTag c .none characters[c]!.remainder
        printLn s!"A cycle of NEXTLARGER characters has been broken at {octal c}."

/-! ## Rounding dimensions -/

/-- Larger than any `fix_word` that can be read. -/
private def infinity : Int := 2 ^ 31 - 1

/--
How many intervals of length `d` it takes to cover the values, going up from the smallest, and
the least `d` that would give a different covering.
-/
private def minCover (values : Array Int) (d : Int) : Nat × Int := Id.run do
  let mut count := 0
  let mut nextD := infinity
  let mut i := 0
  while i < values.size do
    count := count + 1
    let least := values[i]!
    while i < values.size && values[i]! ≤ least + d do
      i := i + 1
    nextD := min nextD (values[i]?.getD infinity - least)
  return (count, nextD)

/-- The smallest interval length found that covers the values with at most `limit` intervals. -/
private def shorten (values : Array Int) (limit : Nat) : Int := Id.run do
  if values.size ≤ limit then
    return 0
  let mut d := (minCover values 0).2
  repeat
    d := d + d
    if (minCover values d).1 ≤ limit then break
  d := d / 2
  repeat
    let (count, nextD) := minCover values d
    if count ≤ limit then break
    d := nextD
  return d

/-- A dimension's values once they have been rounded to fit in a TFM file. -/
private structure Table where
  /-- The words to write, after the zero that starts every table. -/
  entries : Array Int := #[]
  /-- For each value that was given, its position in the table and what it was rounded to. -/
  lookup : Std.HashMap Int (Nat × Int) := {}

private def Table.index (table : Table) (value : Int) : Nat :=
  (table.lookup[value]?.map (·.1)).getD 0

/--
Replace each cluster of values that fits in length `d` by its midpoint, until `excess` values are
gone. As in the original, only the largest value of a cluster is recorded as rounded.
-/
private def makeTable (values : Array Int) (d : Int) (excess : Nat) : Table := Id.run do
  let mut table : Table := {}
  let mut d := d
  let mut excess := excess
  let mut i := 0
  while i < values.size do
    let least := values[i]!
    let index := table.entries.size + 1
    let mut last := least
    i := i + 1
    while i < values.size && values[i]! ≤ least + d do
      table := { table with lookup := table.lookup.insert last (index, last) }
      last := values[i]!
      i := i + 1
      excess := excess - 1
      if excess == 0 then
        d := 0
    let middle := least + (last - least) / 2
    table := { entries := table.entries.push middle
               lookup := table.lookup.insert last (index, middle) }
  return table

private def roundDimension (values : Array Int) (limit : Nat) (what : String) : M Table := do
  let delta := shorten values limit
  if delta > 0 then
    let error := Float.ofInt ((delta + 1) / 2) / Float.ofInt unity
    printLn s!"I had to round some {what}s by {Pascal.showReal error 1 7} units."
  return makeTable values delta (values.size - limit)

private structure Tables where
  widths : Table
  heights : Table
  depths : Table
  italics : Table

private def correctAndCheck : M Tables := do
  if (← get).steps.size > 0 then
    closeLigatureProgram
  let mut pairs : LigatureLoop.Pairs := {}
  for c in [0:256] do
    if ← exists? c then
      pairs ← checkCharacter pairs c
  if let some start := (← get).boundaryLabel then
    pairs ← checkLigatureProgram pairs LigatureLoop.leftBoundary start
  if (← get).sevenBitSafeFlag && (← get).sevenUnsafe then
    printLn "The font is not really seven-bit-safe!"
  if let some (x, y) := pairs.findLoop then
    let left := if x == LigatureLoop.leftBoundary then "boundary" else octal x
    printLn s!"Infinite ligature loop starting with {left} and {octal y}!"
    printLn "All ligatures will be cleared."
    clearLigatures
  doubleCheck
  breakCycles
  return {
    widths := ← roundDimension (← get).widths 255 "width"
    heights := ← roundDimension (← get).heights 15 "height"
    depths := ← roundDimension (← get).depths 15 "depth"
    italics := ← roundDimension (← get).italics 63 "italic correction" }

/-! ## Writing the TFM file -/

private def out (byte : Nat) : M Unit :=
  modify fun s => { s with tfm := s.tfm.push byte.toUInt8 }

private def outSize (size : Nat) : M Unit := do
  out (size / 256)
  out size

private def outWord (word : Int) : M Unit := do
  let word := (word % 2 ^ 32).toNat
  outSize (word / 2 ^ 16)
  outSize word

/-- Convert from design units to a fraction of the design size. -/
private def scale (designUnits x : Int) : Int :=
  if designUnits == unity then x
  else Pascal.round (Float.ofInt x / Float.ofInt designUnits * 1048576.0)

/-- Write a dimension relative to the design size. -/
private def outScaled (x : Int) : M Unit := do
  let { designUnits, .. } ← get
  let mut x := x
  if (Float.ofInt x / Float.ofInt designUnits).abs ≥ 16.0 then
    let amount := Pascal.showReal (Float.ofInt x / Float.ofInt unity) 1 3
    printLn s!"The relative dimension {amount} is too large."
    print "  (Must be less than 16*designsize"
    if designUnits != unity then
      print s!" ={Pascal.showReal (Float.ofInt designUnits / 65536.0) 1 3} designunits"
    printLn ")"
    x := 0
  x := scale designUnits x
  outWord (max (1 - 2 ^ 24) (min x (2 ^ 24 - 1)))

/-- The check sum that METAFONT would compute for a font with these widths. -/
private def checkSum (s : State) (widths : Table) (first last : Nat) : Array Nat := Id.run do
  let mut sums := #[first, last, first, last]
  for c in [first:last + 1] do
    if let some width := s.characters[c]!.width then
      let width := scale s.designUnits ((widths.lookup[width]?.map (·.2)).getD width)
      let term : Int := width + (c + 4) * 2 ^ 22
      sums := sums.zipWith (bs := #[255, 253, 251, 247]) fun (sum : Nat) (modulus : Int) =>
        ((2 * sum + term) % modulus).toNat
  return sums

/--
Where the ligature program must send characters whose own programs start beyond the reach of a
one-byte address.
-/
private structure Redirection where
  /-- The words to put before the program. -/
  prefixWords : Array Step := #[]
  /-- The address to store with each character that has a program. -/
  remainders : Array (Nat × Nat) := #[]

private def redirect (labels : Array (Nat × Nat)) (boundaryChar : Option Nat) : Redirection := Id.run do
  let labels := labels.insertionSort (·.2 < ·.2)
  let base := if boundaryChar.isSome then 1 else 0
  if (labels.back?.map (·.2)).getD 0 + base ≤ 255 then
    return {
      prefixWords := boundaryChar.toArray.map fun c => { skip := 255, next := c }
      remainders := labels.map fun (c, start) => (c, start + base) }
  let mut remainders : Array (Nat × Nat) := #[]
  let mut starts : Array Nat := #[]
  let mut rest := labels
  repeat
    let some (_, start) := rest.back? | break
    if starts.size > 0 && starts.size + start < 256 then break
    remainders := remainders ++ (rest.filter (·.2 == start)).map fun (c, _) => (c, starts.size)
    rest := rest.filter (·.2 != start)
    starts := starts.push start
  let offset := starts.size
  return {
    prefixWords := starts.map fun start =>
      let target := start + offset
      { skip := if boundaryChar.isSome then 255 else 254
        next := boundaryChar.getD 0, op := target / 256, remainder := target % 256 }
    remainders := remainders ++ rest.map fun (c, start) => (c, start + offset) }

private def writeTfm (tables : Tables) : M Unit := do
  let s ← get
  let codes := (Array.range 256).filter fun c => s.characters[c]!.width.isSome
  let first := codes[0]?.getD 1
  let last := codes.back?.getD 0
  let labels := (Array.range (last + 1)).filterMap fun c =>
    let character := s.characters[c]!
    if first ≤ c && character.tag == .lig then some (c, character.remainder) else none
  let { prefixWords, remainders } := redirect labels s.boundaryChar
  let offset := prefixWords.size
  modify fun s => { s with
    characters := remainders.foldl (init := s.characters) fun characters (c, remainder) =>
      characters.modify c ({ · with remainder })
    steps := match s.boundaryLabel with
      | none => s.steps
      | some start => s.steps.modify (s.steps.size - 1) ({ · with
          op := (start + offset) / 256, remainder := (start + offset) % 256 }) }
  let { characters, steps, kerns, recipes, params, .. } ← get
  let dimensions := #[tables.widths, tables.heights, tables.depths, tables.italics]
  let headerWords := s.header.size / 4
  let sizes := dimensions.map (·.entries.size + 1)
    ++ #[steps.size + offset, kerns.size, recipes.size, params.size]
  let fileWords := 6 + headerWords + (last + 1 - first) + sizes.sum
  if fileWords ≥ 2 ^ 15 then
    printLn s!"Sorry, a TFM file can't hold {fileWords} words!"
  outSize fileWords
  outSize headerWords
  outSize first
  outSize last
  sizes.forM outSize
  unless s.checkSumSpecified do
    let sums := checkSum s tables.widths first last
    for i in [0:4] do
      setHeader (checkSumLoc + i) sums[i]!
  for i in [0:4] do
    setHeader (designSizeLoc + i) (s.designSize.toNat / 256 ^ (3 - i))
  unless s.sevenUnsafe do
    setHeader sevenFlagLoc 128
  modify fun s => { s with tfm := s.tfm ++ s.header }
  for c in [first:last + 1] do
    let character := characters[c]!
    out ((character.width.map tables.widths.index).getD 0)
    out (tables.heights.index character.height * 16 + tables.depths.index character.depth)
    out (tables.italics.index character.italic * 4 + character.tag.toNat)
    out character.remainder
  for table in dimensions do
    outWord 0
    table.entries.forM outScaled
  for step in prefixWords ++ steps do
    out step.skip
    out step.next
    out step.op
    out step.remainder
  kerns.forM outScaled
  for recipe in recipes do
    out recipe.top
    out recipe.mid
    out recipe.bot
    out recipe.rep
  if let some slant := params[0]? then
    outWord slant
  (params.extract 1 params.size).forM outScaled

end PlToTf

/-- What PLtoTF makes of a property list. -/
structure PlToTf.Result where
  tfm : ByteArray
  /-- Errors and warnings and, if `isVerbose`, the characters that the program has read. -/
  transcript : String
  /-- Whether the property list has something in it that is not as it should be. -/
  hasErrors : Bool

def plToTf (pl : ByteArray) (isVerbose := false) : PlToTf.Result :=
  let run : PlToTf.M Unit := do
    PlToTf.report s!"{PlToTf.banner}\n"
    PlToTf.readInput
    PlToTf.writeTfm (← PlToTf.correctAndCheck)
  let (_, s) := run.run { input := pl, header := PlToTf.initialHeader, isVerbose }
  { tfm := s.tfm, transcript := s.transcript, hasErrors := s.hasErrors }

end Font

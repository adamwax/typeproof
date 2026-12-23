import Font.Tfm.LigatureLoop

/-!
TFtoPL, version 3.3: converts a TeX font metric file to a property list.

A port of Knuth's `tftopl.web`. Output, messages, and repairs to damaged files follow the original.
-/

namespace Font.TfToPl

def banner : String := "This is TFtoPL, Version 3.3"

/-- Where the parts of a TFM file are, counted in four-byte words, and how long they are. -/
private structure Layout where
  /-- Length of the header. -/
  lh : Nat
  /-- First character code. -/
  bc : Nat
  /-- Last character code. -/
  ec : Nat
  /-- Number of widths. -/
  nw : Nat
  /-- Number of heights. -/
  nh : Nat
  /-- Number of depths. -/
  nd : Nat
  /-- Number of italic corrections. -/
  ni : Nat
  /-- Number of ligature/kern steps. -/
  nl : Nat
  /-- Number of kerns. -/
  nk : Nat
  /-- Number of extensible recipes. -/
  ne : Nat
  /-- Number of font parameters. -/
  np : Nat

namespace Layout

private def headerBase : Nat := 6

private def widthBase (l : Layout) : Nat := headerBase + l.lh + (l.ec + 1 - l.bc)
private def heightBase (l : Layout) : Nat := l.widthBase + l.nw
private def depthBase (l : Layout) : Nat := l.heightBase + l.nh
private def italicBase (l : Layout) : Nat := l.depthBase + l.nd
private def stepBase (l : Layout) : Nat := l.italicBase + l.ni
private def kernBase (l : Layout) : Nat := l.stepBase + l.nl
private def recipeBase (l : Layout) : Nat := l.kernBase + l.nk
private def paramBase (l : Layout) : Nat := l.recipeBase + l.ne
private def size (l : Layout) : Nat := l.paramBase + l.np

private def charInfo (l : Layout) (c : Nat) : Nat := 4 * (headerBase + l.lh + (c - l.bc))
private def step (l : Layout) (i : Nat) : Nat := 4 * (l.stepBase + i)
private def kern (l : Layout) (i : Nat) : Nat := 4 * (l.kernBase + i)
private def recipe (l : Layout) (i : Nat) : Nat := 4 * (l.recipeBase + i)
private def param (l : Layout) (i : Nat) : Nat := 4 * (l.paramBase + i - 1)

end Layout

private def checkSumLoc : Nat := 24
private def designSizeLoc : Nat := 28
private def schemeLoc : Nat := 32
private def familyLoc : Nat := 72
private def sevenFlagLoc : Nat := 92
private def faceLoc : Nat := 95

/-- A `skip` byte this large ends a ligature program; a larger one stops it unconditionally. -/
private def stopFlag : Nat := 128

/-- An `op` byte this large marks a kern. -/
private def kernFlag : Nat := 128

private inductive Tag where
  | none
  | lig
  | list
  | ext
deriving BEq

private inductive FontType where
  | vanilla
  | mathSymbols
  | mathExtension
deriving BEq

private inductive Activity where
  /-- Not known to be reachable. -/
  | unreachable
  /-- Only leads to the start of a program. -/
  | passThrough
  | accessible
deriving BEq, Inhabited

private structure State where
  tfm : ByteArray
  pl : String := ""
  isVerbose : Bool
  transcript : String := ""
  level : Nat := 0
  charsOnLine : Nat := 0
  perfect : Bool := true
  fontType : FontType := .vanilla
  boundaryChar : Option Nat := none

/-- Computations that may give up on the file. -/
private abbrev M := ExceptT Unit (StateM State)

private def print (text : String) : M Unit :=
  modify fun s => { s with transcript := s.transcript ++ text }

/-- Say something that only those who want to follow the program's progress should see. -/
private def report (text : String) : M Unit := do
  if (← get).isVerbose then
    print text

private def printLn (text : String) : M Unit := do
  print text
  print "\n"

private def abort {α : Type} (message : String) : M α := do
  printLn message
  printLn "Sorry, but I can't go on; are you sure this is a TFM?"
  throw ()

private def octal (code : Nat) : String :=
  s!"'{code / 64}{code / 8 % 8}{code % 8}"

/-! ## Access to the file -/

private def byte (loc : Nat) : M Nat :=
  return ((← get).tfm[loc]?.getD 0).toNat

private def setByte (loc value : Nat) : M Unit :=
  modify fun s => { s with tfm := s.tfm.set! loc value.toUInt8 }

private def twoBytes (loc : Nat) : M Nat :=
  return 256 * (← byte loc) + (← byte (loc + 1))

private def word (loc : Nat) : M Nat :=
  return 2 ^ 16 * (← twoBytes loc) + (← twoBytes (loc + 2))

private def readLayout : M Layout := do
  let size := (← get).tfm.size
  if (← byte 0) > 127 then
    abort "The first byte of the input file exceeds 127!"
  if size < 2 then
    abort "The input file is only one byte long!"
  let lf ← twoBytes 0
  if lf == 0 then
    abort "The file claims to have length zero, but that's impossible!"
  if size < 4 * lf then
    abort "The file has fewer bytes than it claims!"
  if size > 4 * lf then
    printLn "There's some extra junk at the end of the TFM file,"
    printLn "but I'll proceed as if it weren't there."
    modify fun s => { s with tfm := s.tfm.extract 0 (4 * lf) }
  let mut sizes : Array Nat := #[]
  for i in [1:12] do
    if (← byte (2 * i)) > 127 then
      abort "One of the subfile sizes is negative!"
    sizes := sizes.push (← twoBytes (2 * i))
  let #[lh, bc, ec, nw, nh, nd, ni, nl, nk, ne, np] := sizes
    | abort "The file has fewer bytes than it claims!"
  if lh < 2 then
    abort s!"The header length is only {lh}!"
  if bc > ec + 1 || ec > 255 then
    abort s!"The character code range {bc}..{ec} is illegal!"
  if nw == 0 || nh == 0 || nd == 0 || ni == 0 then
    abort "Incomplete subfiles for character dimensions!"
  if ne > 256 then
    abort s!"There are {ne} extensible recipes!"
  let layout : Layout := { lh, bc, ec, nw, nh, nd, ni, nl, nk, ne, np }
  if lf != layout.size then
    abort "Subfile sizes don't add up to the stated total!"
  return layout

/-- An unpacked `char_info` word. -/
private structure CharInfo where
  width : Nat
  height : Nat
  depth : Nat
  italic : Nat
  tag : Tag
  remainder : Nat

private def charInfo (l : Layout) (c : Nat) : M CharInfo := do
  let loc := l.charInfo c
  let heightDepth ← byte (loc + 1)
  let italicTag ← byte (loc + 2)
  return {
    width := ← byte loc
    height := heightDepth / 16
    depth := heightDepth % 16
    italic := italicTag / 4
    tag := match italicTag % 4 with
      | 0 => .none
      | 1 => .lig
      | 2 => .list
      | _ => .ext
    remainder := ← byte (loc + 3) }

private def resetTag (l : Layout) (c : Nat) : M Unit := do
  let loc := l.charInfo c + 2
  setByte loc ((← byte loc) / 4 * 4)

private def nonexistent (l : Layout) (c : Nat) : M Bool := do
  if c < l.bc || c > l.ec then
    return true
  return (← byte (l.charInfo c)) == 0

/-! ## Writing the property list -/

private def out (text : String) : M Unit :=
  modify fun s => { s with pl := s.pl ++ text }

private def outLn : M Unit :=
  modify fun s => { s with pl := (s.pl.push '\n').pushn ' ' (3 * s.level) }

private def left : M Unit := do
  modify fun s => { s with level := s.level + 1 }
  out "("

private def right : M Unit := do
  modify fun s => { s with level := s.level - 1 }
  out ")"
  outLn

private def octalValue (value : Nat) : String :=
  " O " ++ String.ofList (Nat.toDigits 8 value)

private def outBcpl (loc : Nat) : M Unit := do
  out " "
  for i in [0:← byte loc] do
    out (String.singleton (Char.ofNat (← byte (loc + 1 + i))))

/-- Fonts for mathematics always show their codes in octal. -/
private def outChar (c : Nat) : M Unit := do
  let char := Char.ofNat c
  if (← get).fontType == .vanilla && char.isAlphanum then
    out s!" C {char}"
  else
    out (octalValue c)

private def outFace (loc : Nat) : M Unit := do
  let face ← byte loc
  if face ≥ 18 then
    out (octalValue face)
  else
    let weight := match face / 2 % 3 with
      | 0 => "M"
      | 1 => "B"
      | _ => "L"
    let slope := if face % 2 == 0 then "R" else "I"
    let expansion := match face / 6 with
      | 0 => "R"
      | 1 => "C"
      | _ => "E"
    out s!" F {weight}{slope}{expansion}"

/-- A `fix_word` in decimal, with just enough digits for PLtoTF to recover every bit of it. -/
private def fixValue (word : Nat) : String := Id.run do
  let negative := word ≥ 2 ^ 31
  let magnitude := if negative then 2 ^ 32 - word else word
  let mut text := s!" R {if negative then "-" else ""}{magnitude / 2 ^ 20}."
  let mut f := 10 * (magnitude % 2 ^ 20) + 5
  let mut delta := 10
  repeat
    if delta > 2 ^ 20 then
      f := f + 2 ^ 19 - delta / 2
    text := text ++ toString (f / 2 ^ 20)
    f := 10 * (f % 2 ^ 20)
    delta := delta * 10
    if f ≤ delta then break
  return text

private def outFix (loc : Nat) : M Unit := do
  out (fixValue (← word loc))

/-! ## Complaints -/

private def startComplaint : M Unit := do
  if (← get).charsOnLine > 0 then
    printLn " "
  modify fun s => { s with perfect := false, charsOnLine := 0 }

private def bad (message : String) : M Unit := do
  startComplaint
  printLn s!"Bad TFM file: {message}"

private def badChar (what : String) (c : Nat) : M Unit :=
  bad s!"{what} nonexistent character {octal c}."

/-- Report the missing character whose code is at `loc`, and use the first character instead. -/
private def correctBadChar (l : Layout) (what : String) (loc : Nat) : M Unit := do
  badChar what (← byte loc)
  setByte loc l.bc

private def rangeError (what : String) (c : Nat) : M Unit := do
  modify fun s => { s with perfect := false }
  printLn " "
  printLn s!"{what} index for character {octal c} is too large;"
  printLn "so I reset it to zero."

/-! ## The header and the parameters -/

/-- Make a string of fewer than `size` bytes fit to be printed in a property list. -/
private def checkBcpl (loc size : Nat) : M Unit := do
  if (← byte loc) ≥ size then
    bad "String is too long; I've shortened it drastically."
    setByte loc 1
  for i in [loc + 1:loc + 1 + (← byte loc)] do
    let char := Char.ofNat (← byte i)
    if char == '(' || char == ')' then
      bad "Parenthesis in string has been changed to slash."
      setByte i '/'.toNat
    else if char < ' ' || char > '~' then
      bad "Nonstandard ASCII code has been blotted out."
      setByte i '?'.toNat
    else
      setByte i char.toUpper.toNat

private def readFontType : M FontType := do
  let tfm := (← get).tfm
  let startsWith (text : String) : Bool :=
    tfm[schemeLoc]!.toNat ≥ text.length
      && tfm.extract (schemeLoc + 1) (schemeLoc + 1 + text.length) == text.toUTF8
  return if startsWith "TEX MATH SY" then .mathSymbols
    else if startsWith "TEX MATH EX" then .mathExtension
    else .vanilla

private def doDesignSize : M Unit := do
  let badDesign (what : String) : M Unit := do
    bad s!"Design size {what}!"
    printLn "I've set it to 10 points."
    out " D 10"
  let size ← word designSizeLoc
  left
  out "DESIGNSIZE"
  if size ≥ 2 ^ 31 then
    badDesign "negative"
  else if size < 2 ^ 20 then
    badDesign "too small"
  else
    out (fixValue size)
  right
  out "(COMMENT DESIGNSIZE IS IN POINTS)"
  outLn
  out "(COMMENT OTHER SIZES ARE MULTIPLES OF DESIGNSIZE)"
  outLn

private def doHeader (l : Layout) : M Unit := do
  if l.lh ≥ 12 then
    checkBcpl schemeLoc 40
    let fontType ← readFontType
    modify fun s => { s with fontType }
    if l.lh ≥ 17 then
      left
      out "FAMILY"
      checkBcpl familyLoc 20
      outBcpl familyLoc
      right
      if l.lh ≥ 18 then
        left
        out "FACE"
        outFace faceLoc
        right
        for i in [18:l.lh] do
          left
          out s!"HEADER D {i}"
          out (octalValue (← word (checkSumLoc + 4 * i)))
          right
    left
    out "CODINGSCHEME"
    outBcpl schemeLoc
    right
  doDesignSize
  left
  out "CHECKSUM"
  out (octalValue (← word checkSumLoc))
  right
  if l.lh > 17 && (← byte sevenFlagLoc) > 127 then
    left
    out "SEVENBITSAFEFLAG TRUE"
    right

/-- Reset a dimension that is not less than 16 design sizes. -/
private def checkFix (what : String) (i loc : Nat) : M Unit := do
  let first ← byte loc
  if first > 0 && first < 255 then
    for j in [0:4] do
      setByte (loc + j) 0
    bad s!"{what} {i} is too big;"
    printLn "I have set it to zero."

private def paramName (fontType : FontType) : Nat → String
  | 1 => "SLANT"
  | 2 => "SPACE"
  | 3 => "STRETCH"
  | 4 => "SHRINK"
  | 5 => "XHEIGHT"
  | 6 => "QUAD"
  | 7 => "EXTRASPACE"
  | i =>
    let names := match fontType with
      | .vanilla => #[]
      | .mathSymbols =>
        #["NUM1", "NUM2", "NUM3", "DENOM1", "DENOM2", "SUP1", "SUP2", "SUP3", "SUB1", "SUB2",
          "SUPDROP", "SUBDROP", "DELIM1", "DELIM2", "AXISHEIGHT"]
      | .mathExtension =>
        #["DEFAULTRULETHICKNESS", "BIGOPSPACING1", "BIGOPSPACING2", "BIGOPSPACING3",
          "BIGOPSPACING4", "BIGOPSPACING5"]
    names[i - 8]?.getD s!"PARAMETER D {i}"

private def doParameters (l : Layout) : M Unit := do
  let { fontType, .. } ← get
  if l.np > 0 then
    left
    out "FONTDIMEN"
    outLn
    for i in [1:l.np + 1] do
      left
      if i > 1 then
        checkFix "Parameter" i (l.param i)
      out (paramName fontType i)
      outFix (l.param i)
      right
    right
  if fontType == .mathSymbols && l.np != 22 then
    printLn s!"Unusual number of fontdimen parameters for a math symbols font ({l.np} not 22)."
  else if fontType == .mathExtension && l.np != 13 then
    printLn s!"Unusual number of fontdimen parameters for an extension font ({l.np} not 13)."

private def checkFixWords (l : Layout) : M Unit := do
  let tables := [("width", l.widthBase), ("height", l.heightBase), ("depth", l.depthBase),
    ("italic", l.italicBase)]
  for (name, base) in tables do
    if (← word (4 * base)) > 0 then
      bad s!"{name}[0] should be zero."
  let checkAll (what : String) (base count : Nat) : M Unit := do
    for i in [0:count] do
      checkFix what i (4 * (base + i))
  checkAll "Width" l.widthBase l.nw
  checkAll "Height" l.heightBase l.nh
  checkAll "Depth" l.depthBase l.nd
  checkAll "Italic correction" l.italicBase l.ni
  checkAll "Kern" l.kernBase l.nk

/-! ## Ligatures and kerns -/

private structure Label where
  c : Nat
  start : Nat
deriving Inhabited

/-- What the ligature program contains, apart from its steps. -/
private structure Program where
  labels : Array Label := #[]
  boundaryLabel : Option Nat := none
  activity : Array Activity := #[]

/-- The step where a character's program starts, given the address stored with the character. -/
private def programStart (l : Layout) (address : Nat) : M Nat := do
  if address < l.nl && (← byte (l.step address)) > stopFlag then
    twoBytes (l.step address + 2)
  else
    return address

private def findBoundary (l : Layout) (program : Program) : M Program := do
  let mut program := program
  if (← byte (l.step 0)) == 255 then
    let c ← byte (l.step 0 + 1)
    left
    out "BOUNDARYCHAR"
    modify fun s => { s with boundaryChar := some c }
    outChar c
    right
    program := { program with activity := program.activity.set! 0 .passThrough }
  let last := l.nl - 1
  if (← byte (l.step last)) == 255 then
    let start ← twoBytes (l.step last + 2)
    if start ≥ l.nl then
      modify fun s => { s with perfect := false }
      printLn " "
      print "Ligature/kern starting index for boundarychar is too large;"
      printLn "so I removed it."
    else
      program := {
        labels := #[{ c := LigatureLoop.leftBoundary, start }]
        boundaryLabel := some start
        activity := program.activity.set! start .accessible }
    program := { program with activity := program.activity.set! last .passThrough }
  return program

/-- Find where every character's program starts, keeping the labels in program order. -/
private def buildLabelTable (l : Layout) (program : Program) : M Program := do
  let mut program := program
  for c in [l.bc:l.ec + 1] do
    let { tag, remainder, .. } ← charInfo l c
    if tag == .lig then
      let start ← programStart l remainder
      if start != remainder && start < l.nl && program.activity[remainder]! == .unreachable then
        program := { program with activity := program.activity.set! remainder .passThrough }
      if start ≥ l.nl then
        modify fun s => { s with perfect := false }
        printLn " "
        printLn s!"Ligature/kern starting index for character {octal c} is too large;"
        printLn "so I removed it."
        resetTag l c
      else
        let position := (program.labels.findIdx? (·.start > start)).getD program.labels.size
        program := { program with
          labels := program.labels.insertIdx! position { c, start }
          activity := program.activity.set! start .accessible }
  return program

private def computeActivity (l : Layout) (activity : Array Activity) : M (Array Activity) := do
  let mut activity := activity
  for i in [0:l.nl] do
    if activity[i]! == .accessible then
      let skip ← byte (l.step i)
      if skip < stopFlag then
        let next := i + 1 + skip
        if next ≥ l.nl then
          bad s!"Ligature/kern step {i} skips too far;"
          printLn "I made it stop."
          setByte (l.step i) stopFlag
        else
          activity := activity.set! next .accessible
  return activity

private def outKernStep (l : Layout) (loc : Nat) : M Unit := do
  let next ← byte (loc + 1)
  if (← nonexistent l next) && (← get).boundaryChar != some next then
    correctBadChar l "Kern step for" (loc + 1)
  left
  out "KRN"
  outChar (← byte (loc + 1))
  let index := (← twoBytes (loc + 2)) - 256 * kernFlag
  if index ≥ l.nk then
    bad "Kern index too large."
    out " R 0.0"
  else
    outFix (l.kern index)
  right

private def outLigatureStep (l : Layout) (loc : Nat) : M Unit := do
  let next ← byte (loc + 1)
  if (← nonexistent l next) && (← get).boundaryChar != some next then
    correctBadChar l "Ligature step for" (loc + 1)
  if ← nonexistent l (← byte (loc + 3)) then
    correctBadChar l "Ligature step produces the" (loc + 3)
  left
  let mut op ← byte (loc + 2)
  if op == 4 || (op > 7 && op != 11) then
    printLn "Ligature step with nonstandard code changed to LIG"
    op := 0
    setByte (loc + 2) 0
  if op % 4 > 1 then
    out "/"
  out "LIG"
  if op % 2 == 1 then
    out "/"
  out ("".pushn '>' (op / 4))
  outChar (← byte (loc + 1))
  outChar (← byte (loc + 3))
  right

/-- Write a step. Inside a comment, how the program goes on from there is left out. -/
private def outStep (l : Layout) (activity : Array Activity) (i : Nat) : M Unit := do
  let loc := l.step i
  if (← byte loc) > stopFlag then
    if (← twoBytes (loc + 2)) ≥ l.nl then
      bad "Ligature unconditional stop command address is too big."
  else if (← byte (loc + 2)) ≥ kernFlag then
    outKernStep l loc
  else
    outLigatureStep l loc
  let skip ← byte loc
  if skip > 0 && (← get).level == 1 then
    if skip ≥ stopFlag then
      out "(STOP)"
    else
      let count := (activity.extract (i + 1) (i + 1 + skip)).countP (· == .accessible)
      out s!"(SKIP D {count})"
    outLn

private def outProgram (l : Layout) (labels : Array Label) (activity : Array Activity) : M Unit := do
  let mut nextLabel := 0
  for i in [0:l.nl] do
    if activity[i]! != .passThrough then
      if activity[i]! == .unreachable then
        if (← get).level == 1 then
          left
          out "COMMENT THIS PART OF THE PROGRAM IS NEVER USED!"
          outLn
      else if (← get).level == 2 then
        right
      repeat
        let some label := labels[nextLabel]? | break
        if label.start != i then break
        left
        out "LABEL"
        if label.c == LigatureLoop.leftBoundary then
          out " BOUNDARYCHAR"
        else
          outChar label.c
        right
        nextLabel := nextLabel + 1
      outStep l activity i
  if (← get).level == 2 then
    right

private def checkForLoops (l : Layout) (boundaryLabel : Option Nat) : M Unit := do
  let mut pairs : LigatureLoop.Pairs := {}
  let mut starts : Array Label := #[]
  for c in [l.bc:l.ec + 1] do
    let { tag, remainder, .. } ← charInfo l c
    if tag == .lig then
      starts := starts.push { c, start := ← programStart l remainder }
  if let some start := boundaryLabel then
    starts := starts.push { c := LigatureLoop.leftBoundary, start }
  for { c, start } in starts do
    let mut i := start
    repeat
      let loc := l.step i
      pairs := (pairs.insert c (← byte (loc + 1)) (← byte (loc + 2)) (← byte (loc + 3))).2
      let skip ← byte loc
      i := if skip ≥ stopFlag then l.nl else i + 1 + skip
      if i ≥ l.nl then break
  if let some (x, y) := pairs.findLoop then
    let left := if x == LigatureLoop.leftBoundary then "boundary" else octal x
    printLn s!"Infinite ligature loop starting with {left} and {octal y}!"
    out "(INFINITE LIGATURE LOOP MUST BE BROKEN!)"
    throw ()

/-- Write the ligature program, and return which of its steps are in use. -/
private def doLigatures (l : Layout) : M (Array Activity) := do
  let mut program : Program := { activity := .replicate l.nl .unreachable }
  if l.nl > 0 then
    program ← findBoundary l program
  program ← buildLabelTable l program
  if l.nl == 0 then
    return #[]
  left
  out "LIGTABLE"
  outLn
  let activity ← computeActivity l program.activity
  outProgram l program.labels activity
  right
  checkForLoops l program.boundaryLabel
  return activity

/-! ## Characters -/

private def checkRecipes (l : Layout) : M Unit := do
  for c in [0:l.ne] do
    for piece in [0:4] do
      let loc := l.recipe c + piece
      let code ← byte loc
      if (code > 0 || piece == 3) && (← nonexistent l code) then
        badChar "Extensible recipe involves the" code
        if piece < 3 then
          setByte loc 0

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

private def outProgramComment (l : Layout) (activity : Array Activity) (remainder : Nat) :
    M Unit := do
  left
  out "COMMENT"
  outLn
  let mut i ← programStart l remainder
  repeat
    outStep l activity i
    let skip ← byte (l.step i)
    i := if skip ≥ stopFlag then l.nl else i + 1 + skip
    if i ≥ l.nl then break
  right

private def outNextLarger (l : Layout) (c remainder : Nat) : M Unit := do
  if ← nonexistent l remainder then
    badChar "Character list link to" remainder
    resetTag l c
  else
    let mut next := remainder
    while next < c && (← charInfo l next).tag == .list do
      next := (← charInfo l next).remainder
    if next == c then
      bad "Cycle in a character list!"
      printLn s!"Character {octal c} now ends the list."
      resetTag l c
    else
      left
      out "NEXTLARGER"
      outChar remainder
      right

private def outRecipe (l : Layout) (c remainder : Nat) : M Unit := do
  if remainder ≥ l.ne then
    rangeError "Extensible" c
    resetTag l c
  else
    left
    out "VARCHAR"
    outLn
    for (name, piece) in [("TOP", 0), ("MID", 1), ("BOT", 2), ("REP", 3)] do
      let code ← byte (l.recipe remainder + piece)
      if piece == 3 || code > 0 then
        left
        out name
        outChar (if ← nonexistent l code then c else code)
        right
    right

private def doCharacter (l : Layout) (activity : Array Activity) (c : Nat) (info : CharInfo) :
    M Unit := do
  reportProgress c
  left
  out "CHARACTER"
  outChar c
  outLn
  left
  out "CHARWD"
  if info.width ≥ l.nw then
    rangeError "Width" c
  else
    outFix (4 * (l.widthBase + info.width))
  right
  let dimension (name what : String) (index count base : Nat) : M Unit := do
    if index > 0 then
      if index ≥ count then
        rangeError what c
      else
        left
        out name
        outFix (4 * (base + index))
        right
  dimension "CHARHT" "Height" info.height l.nh l.heightBase
  dimension "CHARDP" "Depth" info.depth l.nd l.depthBase
  dimension "CHARIC" "Italic correction" info.italic l.ni l.italicBase
  match info.tag with
  | .none => pure ()
  | .lig => outProgramComment l activity info.remainder
  | .list => outNextLarger l c info.remainder
  | .ext => outRecipe l c info.remainder
  right

private def translate : M Unit := do
  report s!"{banner}\n"
  let l ← readLayout
  doHeader l
  doParameters l
  checkFixWords l
  let activity ← doLigatures l
  checkRecipes l
  for c in [l.bc:l.ec + 1] do
    let info ← charInfo l c
    if info.width > 0 then
      doCharacter l activity c info
  report ".\n"
  unless (← get).perfect do
    out "(COMMENT THE TFM FILE WAS BAD, SO THE DATA HAS BEEN CHANGED!)"
    outLn

/-- What TFtoPL makes of a font metric file. -/
structure Result where
  pl : String
  /-- Errors and warnings and, if `isVerbose`, the characters that the program has read. -/
  transcript : String
  /-- Whether the file was good enough to be read to its end. -/
  isComplete : Bool

end TfToPl

def tfToPl (tfm : ByteArray) (isVerbose := false) : TfToPl.Result :=
  let (outcome, s) := TfToPl.translate.run.run { tfm, isVerbose }
  { pl := s.pl, transcript := s.transcript, isComplete := outcome.isOk }

end Font

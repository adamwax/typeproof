import Tex.XeTeX.Fonts

/-!
# Loading font metrics (§560–§576)

A TFM file is checked as a whole before anything of it is stored. Characters, ligature and kerning instructions and
extensible recipes keep the form they have in the file.
-/

namespace Tex.Engine

/-- §564. A big-endian word of the file; a word after the end of the file is 0. -/
private def fileWord (bytes : ByteArray) (k : Int32) : Int32 :=
  let byte (offset : Nat) : UInt32 := (bytes[4 * k.toNatClampNeg + offset]?.getD 0).toUInt32
  ⟨byte 0 <<< 24 ||| byte 1 <<< 16 ||| byte 2 <<< 8 ||| byte 3⟩

/-- §565. What the first words of a TFM file say about its parts, and the numbers of the words where those start. -/
private structure Shape where
  bc : Int32
  ec : Int32
  nw : Int32
  nh : Int32
  nd : Int32
  ni : Int32
  nl : Int32
  nk : Int32
  ne : Int32
  np : Int32
  /-- The first word after the header. -/
  start : Int32
  /-- The number of words in the file. -/
  total : Int32

namespace Shape

/-- §565. Reads the sizes of the parts, or returns `none` if they are inconsistent. -/
private def read? (bytes : ByteArray) : Option Shape := do
  let sizes := (List.range 6).flatMap fun k =>
    let word := fileWord bytes (Int32.ofNat k)
    [upper word, lower word]
  let [lf, lh, bc, ec, nw, nh, nd, ni, nl, nk, ne, np] := sizes | none
  guard (sizes.all (· < 0x8000))
  guard (bc <= ec + 1 && ec <= 255)
  guard (lf == 6 + lh + (ec - bc + 1) + nw + nh + nd + ni + nl + nk + ne + np)
  guard (nw != 0 && nh != 0 && nd != 0 && ni != 0)
  let (bc, ec) := if bc > 255 then (1, 0) else (bc, ec)
  return { bc, ec, nw, nh, nd, ni, nl, nk, ne, np, start := 6 + lh, total := lf }

private def widths (s : Shape) : Int32 := s.start + (s.ec - s.bc + 1)
private def heights (s : Shape) : Int32 := s.widths + s.nw
private def depths (s : Shape) : Int32 := s.heights + s.nh
private def italics (s : Shape) : Int32 := s.depths + s.nd
private def ligKerns (s : Shape) : Int32 := s.italics + s.ni
private def kerns (s : Shape) : Int32 := s.ligKerns + s.nl
private def recipes (s : Shape) : Int32 := s.kerns + s.nk
private def params (s : Shape) : Int32 := s.recipes + s.ne

variable (s : Shape) (bytes : ByteArray)

/-- §554. The information word of a character, which must be in range. -/
private def charWord (c : Int32) : Int32 := fileWord bytes (s.start + c - s.bc)

private def inRange (c : Int32) : Bool := c >= s.bc && c <= s.ec
/-- §573. Whether the font has a character. -/
private def hasChar (c : Int32) : Bool := s.inRange c && charExists (s.charWord bytes c)

/-- §570. Whether the characters that follow `d` in a list of ever larger ones lead back to `c`. -/
private partial def isCyclic (c d : Int32) : Bool :=
  if d < c then
    let word := s.charWord bytes d
    if charTag word != listTag then false else isCyclic c (remByte word)
  else d == c

/-- §569, §570 -/
private def isValidChar (c : Int32) : Bool :=
  let word := s.charWord bytes c
  let remainder := byte3 word
  let tag := charTag word
  byte0 word < s.nw && byte1 word / 16 < s.nh && byte1 word % 16 < s.nd && byte2 word / 4 < s.ni &&
    if tag == ligTag then remainder < s.nl
    else if tag == extTag then remainder < s.ne
    else if tag == listTag then s.inRange remainder && !s.isCyclic bytes c remainder
    else true

/-- §573. The boundary character, or `nonChar` if there is none. -/
private def boundaryChar : Int32 :=
  let word := fileWord bytes s.ligKerns
  if s.nl > 0 && byte0 word == 255 then byte1 word else nonChar

/-- §573 -/
private def isValidLigKern (k : Int32) : Bool :=
  let word := fileWord bytes (s.ligKerns + k)
  let (a, b, c, d) := (byte0 word, byte1 word, byte2 word, byte3 word)
  if a > 128 then 256 * c + d < s.nl
  else (b == s.boundaryChar bytes || s.hasChar bytes b) &&
    (if c < 128 then s.hasChar bytes d else 256 * (c - 128) + d < s.nk) && (a == 128 || k + a + 1 < s.nl)

/-- §574 -/
private def isValidRecipe (k : Int32) : Bool :=
  let word := fileWord bytes (s.recipes + k)
  [byte0 word, byte1 word, byte2 word].all (fun c => c == 0 || s.hasChar bytes c) && s.hasChar bytes (byte3 word)

/-- §571. Whether a word is a dimension between -16 and 16. -/
private def isValidDimen (k : Int32) : Bool :=
  let a := byte0 (fileWord bytes k)
  a == 0 || a == 255

/-- §568–§575. Whether the file is well-formed; `scale` multiplies a dimension by the size of the font. -/
private def isValid (scale : Int32 → Scaled) : Bool := Id.run do
  let all (first last : Int32) (isValid : Int32 → Bool) : Bool := Id.run do
    for k in upTo first last do
      if !isValid k then return false
    return true
  return bytes.size >= 4 * s.total.toNatClampNeg && s.start >= 8 && fileWord bytes 7 >= 16 * unity
    && all s.bc s.ec (s.isValidChar bytes)
    && all s.widths (s.ligKerns - 1) (isValidDimen bytes)
    && [s.widths, s.heights, s.depths, s.italics].all (fun k => scale (fileWord bytes k) == 0)
    && all 0 (s.nl - 1) (s.isValidLigKern bytes)
    && all s.kerns (s.recipes - 1) (isValidDimen bytes)
    && all 0 (s.ne - 1) (s.isValidRecipe bytes)
    && all (s.params + 1) (s.params + s.np - 1) (isValidDimen bytes)

end Shape

/-- §572. Halves the size `z` until it is below 2²³, and returns it with 16 times the power of 2 that this took. -/
private partial def reduceSize (z alpha : Int32) : Int32 × Int32 :=
  if z >= 0x800000 then reduceSize (z / 2) (alpha + alpha) else (z, alpha)

/-- §571. Multiplies a dimension from the file by the size of the font, of which `reduceSize` gave `z` and `alpha`. -/
private def scaleDimen (z alpha word : Int32) : Scaled :=
  let scaled := ((byte3 word * z / 256 + byte2 word * z) / 256 + byte1 word * z) / (256 / alpha)
  if byte0 word == 0 then scaled else scaled - alpha * z

/-- §571. The dimension that a file about a font gives as `word`, a multiple of the font's `size`. -/
def fromFixWord (size word : Int32) : Scaled :=
  let (z, alpha) := reduceSize size 16
  scaleDimen z alpha word

/-- §561. Starts a message about a font with the identifier `u`; `s` is as for `readFontInfo`. -/
private def startFontError (u : Pointer) (nom aire : StrNumber) (s : Scaled) : Proc Unit := proc do
  printErr "Font "
  sprintCs u
  printChar '='
  printFileName nom aire (← if ← isXeTeX.get then curExt.get else pure emptyString)
  if s >= 0 then
    print " at "
    printScaled s
    print "pt"
  else if s != -1000 then
    print " scaled "
    printInt (-s)

/-- §561. Reports that a font cannot be loaded for a reason. -/
private def reportBadFont (u : Pointer) (nom aire : StrNumber) (s : Scaled) (reason : String) : Proc Unit := proc do
  if (← suppressFontNotFoundError.get) != 0 then return
  startFontError u nom aire s
  print reason
  help #["I wasn't able to read the size data for this font,",
    "so I will ignore the font specification.",
    "[Wizards can fix TFM files using TFtoPL/PLtoTF.]",
    "You might try inserting a different font spec;",
    "e.g., type `I\\font<same font id>=<substitute font name>'."]
  error

/-- §567 -/
private def reportNoRoom (u : Pointer) (nom aire : StrNumber) (s : Scaled) : Proc Unit := proc do
  startFontError u nom aire s
  print " not loaded: Not enough room left"
  help #["I'm afraid I won't be able to make use of this font,",
    "because my memory for character-size data is too small.",
    "If you're really stuck, ask a wizard to enlarge me.",
    "Or maybe try `I\\font<same font id>=<name of loaded font>'."]
  error

/-- §566–§576. Stores a font whose file is well-formed, and returns its number. The arguments `scale`, `designSize` and
`size` are as in `readFontInfo`. -/
private def storeFont (shape : Shape) (bytes : ByteArray) (nom aire : StrNumber) (scale : Int32 → Scaled)
    (designSize size : Scaled) : Proc Int32 := proc do
  let f := (← fontPtr.get) + 1
  let place := (← fmemPtr.get) - shape.start
  let copy (first last : Int32) (f : Int32 → Int32) : TexM Unit := do
    for k in upTo first last do fontInfo.set (place + k) (f (fileWord bytes k))
  copy shape.start (shape.widths - 1) id
  copy shape.widths (shape.ligKerns - 1) scale
  copy shape.ligKerns (shape.kerns - 1) id
  copy shape.kerns (shape.recipes - 1) scale
  copy shape.recipes (shape.params - 1) id
  copy shape.params (shape.params + shape.np - 1) scale
  if shape.np > 0 then fontInfo.set (place + shape.params) (fileWord bytes shape.params >>> 4)
  for k in upTo shape.np 6 do fontInfo.set (place + shape.params + k) 0
  let bchar := shape.boundaryChar bytes
  let lastInstruction := fileWord bytes (shape.kerns - 1)
  let label := 256 * byte2 lastInstruction + byte3 lastInstruction
  let ligKernBase' := place + shape.ligKerns
  charBase.set f (place + shape.start - shape.bc)
  widthBase.set f (place + shape.widths)
  heightBase.set f (place + shape.heights)
  depthBase.set f (place + shape.depths)
  italicBase.set f (place + shape.italics)
  ligKernBase.set f ligKernBase'
  kernBase.set f (place + shape.kerns - kernBaseOffset)
  extenBase.set f (place + shape.recipes)
  paramBase.set f (place + shape.params - 1)
  fontCheck.set f (fileWord bytes 6)
  fontDsize.set f designSize
  fontSize.set f size
  fontParams.set f (max shape.np 7)
  hyphenChar.set f (← defaultHyphenChar.get)
  skewChar.set f (← defaultSkewChar.get)
  bcharLabel.set f
    (if shape.nl > 0 && byte0 lastInstruction == 255 && label < shape.nl then label + ligKernBase' else nonAddress)
  fontBchar.set f bchar
  fontFalseBchar.set f (if shape.hasChar bytes bchar then nonChar else bchar)
  fontName.set f nom
  fontArea.set f aire
  fontBc.set f shape.bc
  fontEc.set f shape.ec
  fontGlue.set f null
  fontUsed.set f 0
  fmemPtr.set (place + shape.params + max shape.np 7)
  fontPtr.set f
  return f

/-- Makes a copy of font `f`, and returns its number. The copy has the same characters and parameters, but none of the
tables in `fontCodes`. -/
def copyFont (f : Int32) : Proc Int32 := proc do
  let start := min ((← charBase.get f) + (← fontBc.get f)) ((← paramBase.get f) + 1)
  let stop := (← paramBase.get f) + (← fontParams.get f) + 1
  let place ← fmemPtr.get
  let distance := place - start
  let copy := (← fontPtr.get) + 1
  if copy > (← config (·.fontMax)) then overflow "maximum internal font number" (← config (·.fontMax))
  if stop + distance > (← config (·.fontMemSize)) then overflow "font memory" (← config (·.fontMemSize))
  for k in upTo start (stop - 1) do fontInfo.set (k + distance) (← fontInfo.get k)
  for k in upTo 0 letterShift.offset.toInt32 do
    let value : FontField := ⟨k.toUInt32⟩
    value.set copy (← value.get f)
  for base in [charBase, widthBase, heightBase, depthBase, italicBase, ligKernBase, kernBase, extenBase, paramBase] do
    base.set copy ((← base.get f) + distance)
  if (← bcharLabel.get f) != nonAddress then bcharLabel.set copy ((← bcharLabel.get f) + distance)
  fontGlue.set copy null
  fontUsed.set copy 0
  fmemPtr.set (stop + distance)
  fontPtr.set copy
  return copy

/-- The area of a font that `\pdfcopyfont` has made, so that TeX does not take it for the font itself. -/
def copyArea : String := "///..."

/-- Whether a document only asks if a font is there. It switches off the error for one that isn't, and compares what it gets with
`\nullfont`. The package `fontspec` always switches the error off, but most of what it defines is for loading. -/
private def onlyAsks (u : Pointer) : TexM Bool := do
  if (← suppressFontNotFoundError.get) <= 0 then return false
  let name ← if u >= hashBase then pure (decode (← stringBytes (← text u))) else pure ""
  return name == "l__fontspec_primitive_font" || !name.contains "fontspec"

/-- Loads an OpenType font whose name goes on with `ext`. The other arguments and the result are those of `readFontInfo`. -/
private def loadOpenTypeFont (u : Pointer) (nom aire ext : StrNumber) (s : Scaled) : Proc Int32 := proc do
  let some opened ← openFont? (← fileName nom aire ext) s (← onlyAsks u) | return nullFont
  let { name, size, designSize, .. } := opened.font
  let values := opened.font.parameters
  let known := (← xeTeXState).fonts.findIdx? (·.any fun { font, .. } => font.name == name && font.size == size)
  if let some f := known then return Int32.ofNat f
  let f := (← fontPtr.get) + 1
  let place ← fmemPtr.get
  let count := Int32.ofNat values.size
  if f > (← config (·.fontMax)) || place + count > (← config (·.fontMemSize)) then
    reportNoRoom u nom aire s
    return nullFont
  for k in upTo 0 (count - 1) do fontInfo.set (place + k) (Int32.ofInt values[k.toNatClampNeg]!)
  openType.set f (if opened.font.face.isMath then 2 else 1)
  fontName.set f (← stringNumber name)
  fontArea.set f emptyString
  fontSize.set f (Int32.ofInt size)
  fontDsize.set f (Int32.ofInt designSize)
  fontCheck.set f 0
  fontBc.set f 1
  fontEc.set f 0
  bcharLabel.set f nonAddress
  fontBchar.set f nonChar
  fontFalseBchar.set f nonChar
  fontParams.set f count
  paramBase.set f (place - 1)
  hyphenChar.set f (← defaultHyphenChar.get)
  skewChar.set f (← defaultSkewChar.get)
  fontGlue.set f null
  fontUsed.set f 0
  fmemPtr.set (place + count)
  fontPtr.set f
  changeXeTeXState fun state =>
    let missing := f.toNatClampNeg - state.fonts.size
    { state with fonts := (state.fonts ++ Array.replicate missing none).push opened }
  if opened.font.glyph 0x20 == 0 then charWarning f 0x20
  return f

/-- Loads a font from its metrics. `openOther` looks for another font if there are none. -/
private def readMetrics (u : Pointer) (nom aire : StrNumber) (s : Scaled) (openOther : TexM Int32) : Proc Int32 := proc do
  let name ← fileName nom aire tfmExtension
  let some bytes ← readBytes name
    | let f ← openOther
      if f == nullFont then
        let what := if ← isXeTeX.get then "file or installed font" else "file"
        reportBadFont u nom aire s s!" not loadable: Metric (TFM) {what} not found"
      return f
  let bad : TexM Int32 := do
    reportBadFont u nom aire s " not loadable: Bad metric (TFM) file"
    return nullFont
  let some shape := Shape.read? bytes | bad
  let size := shape.params + max shape.np 7 - shape.start
  if (← fontPtr.get) == (← config (·.fontMax)) || (← fmemPtr.get) + size > (← config (·.fontMemSize)) then
    reportNoRoom u nom aire s
    return nullFont
  let designSize : Scaled := ⟨(fileWord bytes 7).toUInt32 >>> 4⟩
  let size ← if s == -1000 then pure designSize else if s >= 0 then pure s else xnOverD designSize (-s) 1000
  let scale := fromFixWord size
  if !shape.isValid bytes scale then return ← bad
  if ← isXeTeX.get then traceFontFile name
  storeFont shape bytes nom aire scale designSize size

/-- §560. Loads a font for the identifier `u`, and returns its number, or `nullFont` if that is impossible. The size `s`
is a dimension if it is positive, and otherwise minus the magnification times 1000. XeTeX prefers OpenType fonts for names in
quotation marks, and metrics for all others. The latter lose what looks like an extension. -/
def readFontInfo (u : Pointer) (nom aire : StrNumber) (s : Scaled) : Proc Int32 := proc do
  if !(← isXeTeX.get) then return ← readMetrics u nom aire s (return nullFont)
  traceFont do
    printNl s!"Requested font \"{← fileName nom aire (← curExt.get)}\""
    if s < 0 then
      print " scaled "
      printInt (-s)
    else
      print " at "
      printScaled s
      print "pt"
  let isQuoted ← isNameQuoted.get
  let f ← if isQuoted then loadOpenTypeFont u nom aire (← curExt.get) s else pure nullFont
  if f != nullFont then return f
  let f ← readMetrics u nom aire s (if isQuoted then return nullFont else loadOpenTypeFont u nom aire emptyString s)
  if f == nullFont then traceFont do printNl " -> font not found, using \"nullfont\""
  return f

/-- Loads font `f` once more for the identifier `u`, with more space between its letters, and returns its number. The
space is given in thousandths of a quad. -/
def letterspaceFont (u : Pointer) (f space : Int32) : Proc Int32 := proc do
  let spaced ← readFontInfo u (← fontName.get f) emptyString (← fontSize.get f)
  if spaced != nullFont then
    let extra := roundXnOverD (← quad spaced) space 1000
    for k in upTo (← widthBase.get spaced) ((← heightBase.get spaced) - 1) do fontInfo.modify k (· + extra)
    let name := decode (← stringBytes (← fontName.get f))
    fontName.set spaced (← stringNumber s!"{name}{if space > 0 then "+" else ""}{space}ls")
    spacedFont.set spaced f
    letterShift.set spaced (extra / 2)
  return spaced

end Tex.Engine

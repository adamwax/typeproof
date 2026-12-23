import Std.Data.HashMap

/-! Which glyph a character code names, and which text a glyph name stands for. -/

namespace Pdf

def words (text : String) : Array String :=
  (text.split Char.isWhitespace).toArray.map (·.toString) |>.filter (!·.isEmpty)

/-- The names a compact font may use without spelling them out, in the order CFF numbers them. -/
def standardStrings : Array String := words "
    .notdef space exclam quotedbl numbersign dollar percent ampersand quoteright parenleft
    parenright asterisk plus comma hyphen period slash zero one two three four five six seven
    eight nine colon semicolon less equal greater question at A B C D E F G H I J K L M N O P Q
    R S T U V W X Y Z bracketleft backslash bracketright asciicircum underscore quoteleft a b c
    d e f g h i j k l m n o p q r s t u v w x y z braceleft bar braceright asciitilde
    exclamdown cent sterling fraction yen florin section currency quotesingle quotedblleft
    guillemotleft guilsinglleft guilsinglright fi fl endash dagger daggerdbl periodcentered
    paragraph bullet quotesinglbase quotedblbase quotedblright guillemotright ellipsis
    perthousand questiondown grave acute circumflex tilde macron breve dotaccent dieresis ring
    cedilla hungarumlaut ogonek caron emdash AE ordfeminine Lslash Oslash OE ordmasculine ae
    dotlessi lslash oslash oe germandbls onesuperior logicalnot mu trademark Eth onehalf
    plusminus Thorn onequarter divide brokenbar degree thorn threequarters twosuperior
    registered minus eth multiply threesuperior copyright Aacute Acircumflex Adieresis Agrave
    Aring Atilde Ccedilla Eacute Ecircumflex Edieresis Egrave Iacute Icircumflex Idieresis
    Igrave Ntilde Oacute Ocircumflex Odieresis Ograve Otilde Scaron Uacute Ucircumflex
    Udieresis Ugrave Yacute Ydieresis Zcaron aacute acircumflex adieresis agrave aring atilde
    ccedilla eacute ecircumflex edieresis egrave iacute icircumflex idieresis igrave ntilde
    oacute ocircumflex odieresis ograve otilde scaron uacute ucircumflex udieresis ugrave
    yacute ydieresis zcaron exclamsmall Hungarumlautsmall dollaroldstyle dollarsuperior
    ampersandsmall Acutesmall parenleftsuperior parenrightsuperior twodotenleader
    onedotenleader zerooldstyle oneoldstyle twooldstyle threeoldstyle fouroldstyle fiveoldstyle
    sixoldstyle sevenoldstyle eightoldstyle nineoldstyle commasuperior threequartersemdash
    periodsuperior questionsmall asuperior bsuperior centsuperior dsuperior esuperior isuperior
    lsuperior msuperior nsuperior osuperior rsuperior ssuperior tsuperior ff ffi ffl
    parenleftinferior parenrightinferior Circumflexsmall hyphensuperior Gravesmall Asmall
    Bsmall Csmall Dsmall Esmall Fsmall Gsmall Hsmall Ismall Jsmall Ksmall Lsmall Msmall Nsmall
    Osmall Psmall Qsmall Rsmall Ssmall Tsmall Usmall Vsmall Wsmall Xsmall Ysmall Zsmall
    colonmonetary onefitted rupiah Tildesmall exclamdownsmall centoldstyle Lslashsmall
    Scaronsmall Zcaronsmall Dieresissmall Brevesmall Caronsmall Dotaccentsmall Macronsmall
    figuredash hypheninferior Ogoneksmall Ringsmall Cedillasmall questiondownsmall oneeighth
    threeeighths fiveeighths seveneighths onethird twothirds zerosuperior foursuperior
    fivesuperior sixsuperior sevensuperior eightsuperior ninesuperior zeroinferior oneinferior
    twoinferior threeinferior fourinferior fiveinferior sixinferior seveninferior eightinferior
    nineinferior centinferior dollarinferior periodinferior commainferior Agravesmall
    Aacutesmall Acircumflexsmall Atildesmall Adieresissmall Aringsmall AEsmall Ccedillasmall
    Egravesmall Eacutesmall Ecircumflexsmall Edieresissmall Igravesmall Iacutesmall
    Icircumflexsmall Idieresissmall Ethsmall Ntildesmall Ogravesmall Oacutesmall
    Ocircumflexsmall Otildesmall Odieresissmall OEsmall Oslashsmall Ugravesmall Uacutesmall
    Ucircumflexsmall Udieresissmall Yacutesmall Thornsmall Ydieresissmall 001.000 001.001
    001.002 001.003 Black Bold Book Light Medium Regular Roman Semibold"

/-- A name for each of the 256 codes, empty where the code stands for nothing. -/
abbrev Encoding := Array String

namespace Encoding

/-- Lays out runs of names, each starting at its own code. -/
def ofRuns (runs : List (Nat × Array String)) : Encoding :=
  runs.foldl (init := .replicate 256 "") fun encoding (first, names) =>
    names.size.fold (init := encoding) fun index _ encoding => encoding.set! (first + index) names[index]

/-- `StandardEncoding`, which numbers the first 149 standard strings in order but with gaps. -/
def standard : Encoding :=
  let run (code first last : Nat) := (code, standardStrings.extract first (last + 1))
  ofRuns [run 32 1 95, run 161 96 110, run 177 111 114, run 182 115 122, run 191 123 123, run 193 124 131,
    run 202 132 133, run 205 134 137, run 225 138 138, run 227 139 139, run 232 140 143, run 241 144 144,
    run 245 145 145, run 248 146 149]

/-- The printing characters of ASCII, which differ from `StandardEncoding` in two quotes. -/
def ascii : Array String :=
  standard.extract 32 127 |>.set! 7 "quotesingle" |>.set! 64 "grave"

def winAnsi : Encoding := ofRuns [(32, ascii), (127, #["bullet"]), (128, words "
    Euro bullet quotesinglbase florin quotedblbase ellipsis dagger daggerdbl circumflex
    perthousand Scaron guilsinglleft OE bullet Zcaron bullet bullet quoteleft quoteright
    quotedblleft quotedblright bullet endash emdash tilde trademark scaron guilsinglright oe
    bullet zcaron Ydieresis space exclamdown cent sterling currency yen brokenbar section
    dieresis copyright ordfeminine guillemotleft logicalnot hyphen registered macron degree
    plusminus twosuperior threesuperior acute mu paragraph periodcentered cedilla onesuperior
    ordmasculine guillemotright onequarter onehalf threequarters questiondown Agrave Aacute
    Acircumflex Atilde Adieresis Aring AE Ccedilla Egrave Eacute Ecircumflex Edieresis Igrave
    Iacute Icircumflex Idieresis Eth Ntilde Ograve Oacute Ocircumflex Otilde Odieresis multiply
    Oslash Ugrave Uacute Ucircumflex Udieresis Yacute Thorn germandbls agrave aacute
    acircumflex atilde adieresis aring ae ccedilla egrave eacute ecircumflex edieresis igrave
    iacute icircumflex idieresis eth ntilde ograve oacute ocircumflex otilde odieresis divide
    oslash ugrave uacute ucircumflex udieresis yacute thorn ydieresis")]

def macRomanUpper : Array String := words "
    Adieresis Aring Ccedilla Eacute Ntilde Odieresis Udieresis aacute agrave acircumflex
    adieresis atilde aring ccedilla eacute egrave ecircumflex edieresis iacute igrave
    icircumflex idieresis ntilde oacute ograve ocircumflex odieresis otilde uacute ugrave
    ucircumflex udieresis dagger degree cent sterling section bullet paragraph germandbls
    registered copyright trademark acute dieresis notequal AE Oslash infinity plusminus
    lessequal greaterequal yen mu partialdiff summation product pi integral ordfeminine
    ordmasculine Omega ae oslash questiondown exclamdown logicalnot radical florin approxequal
    Delta guillemotleft guillemotright ellipsis space Agrave Atilde Otilde OE oe endash emdash
    quotedblleft quotedblright quoteleft quoteright divide lozenge ydieresis Ydieresis fraction
    currency guilsinglleft guilsinglright fi fl daggerdbl periodcentered quotesinglbase
    quotedblbase perthousand Acircumflex Ecircumflex Aacute Edieresis Egrave Iacute Icircumflex
    Idieresis Igrave Oacute Ocircumflex apple Ograve Uacute Ucircumflex Ugrave dotlessi
    circumflex tilde macron breve dotaccent ring cedilla hungarumlaut ogonek caron"

def macRoman : Encoding := ofRuns [(32, ascii), (128, macRomanUpper)]

/-- The encoding inside the font Symbol. -/
def symbol : Encoding := ofRuns [(32, words "
    space exclam universal numbersign existential percent ampersand suchthat parenleft parenright asteriskmath plus
    comma minus period slash zero one two three four five six seven eight nine colon semicolon less equal greater
    question congruent Alpha Beta Chi Delta Epsilon Phi Gamma Eta Iota theta1 Kappa Lambda Mu Nu Omicron Pi Theta
    Rho Sigma Tau Upsilon sigma1 Omega Xi Psi Zeta bracketleft therefore bracketright perpendicular underscore
    radicalex alpha beta chi delta epsilon phi gamma eta iota phi1 kappa lambda mu nu omicron pi theta rho sigma tau
    upsilon omega1 omega xi psi zeta braceleft bar braceright similar"), (160, words "
    Euro Upsilon1 minute lessequal fraction infinity florin club diamond heart spade arrowboth arrowleft arrowup
    arrowright arrowdown degree plusminus second greaterequal multiply proportional partialdiff bullet divide
    notequal equivalence approxequal ellipsis arrowvertex arrowhorizex carriagereturn aleph Ifraktur Rfraktur
    weierstrass circlemultiply circleplus emptyset intersection union propersuperset reflexsuperset notsubset
    propersubset reflexsubset element notelement angle gradient registerserif copyrightserif trademarkserif product
    radical dotmath logicalnot logicaland logicalor arrowdblboth arrowdblleft arrowdblup arrowdblright arrowdbldown
    lozenge angleleft registersans copyrightsans trademarksans summation parenlefttp parenleftex parenleftbt
    bracketlefttp bracketleftex bracketleftbt bracelefttp braceleftmid braceleftbt braceex"), (241, words "
    angleright integral integraltp integralex integralbt parenrighttp parenrightex parenrightbt bracketrighttp
    bracketrightex bracketrightbt bracerighttp bracerightmid bracerightbt")]

/-- The encoding inside the font ZapfDingbats. -/
def zapfDingbats : Encoding := ofRuns [(32, words "
    space a1 a2 a202 a3 a4 a5 a119 a118 a117 a11 a12 a13 a14 a15 a16 a105 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26
    a27 a28 a6 a7 a8 a9 a10 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
    a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70 a71 a72 a73 a74 a203 a75 a204
    a76 a77 a78 a79 a81 a82 a83 a84 a97 a98 a99 a100"), (128, words "
    a89 a90 a93 a94 a91 a92 a205 a85 a206 a86 a87 a88 a95 a96"), (161, words "
    a101 a102 a103 a104 a106 a107 a108 a112 a111 a110 a109 a120 a121 a122 a123 a124 a125 a126 a127 a128 a129 a130
    a131 a132 a133 a134 a135 a136 a137 a138 a139 a140 a141 a142 a143 a144 a145 a146 a147 a148 a149 a150 a151 a152
    a153 a154 a155 a156 a157 a158 a159 a160 a161 a163 a164 a196 a165 a192 a166 a167 a168 a169 a170 a171 a172 a173
    a162 a174 a175 a176 a177 a178 a179 a193 a180 a199 a181 a200 a182"), (241, words "
    a201 a183 a184 a197 a185 a194 a198 a186 a195 a187 a188 a189 a190 a191")]

/-- The order of glyphs in the original Macintosh fonts, by which TrueType fonts refer to names. -/
def macGlyphs : Array String :=
  #[".notdef", ".null", "nonmarkingreturn"] ++ ascii ++ macRomanUpper ++ words "
    Lslash lslash Scaron scaron Zcaron zcaron brokenbar Eth eth Yacute yacute Thorn thorn minus
    multiply onesuperior twosuperior threesuperior onehalf onequarter threequarters franc
    Gbreve gbreve Idotaccent Scedilla scedilla Cacute cacute Ccaron ccaron dcroat"

def named? : String → Option Encoding
  | "StandardEncoding" => some standard
  | "WinAnsiEncoding" => some winAnsi
  | "MacRomanEncoding" => some macRoman
  | _ => none

end Encoding

namespace GlyphNames

def hexadecimal? (text : String) : Option Nat :=
  if text.isEmpty then none
  else text.foldl (init := some 0) fun value digit => do
    let value ← value
    if digit.isDigit then some (value * 16 + (digit.toNat - '0'.toNat))
    else if 'A' ≤ digit && digit ≤ 'F' then some (value * 16 + (digit.toNat - 'A'.toNat + 10))
    else none

/-- Reads one of Adobe's glyph lists: a name, then the code points it stands for. -/
def readList (text : String) : Std.HashMap String String :=
  (text.split '\n').fold (init := {}) fun list line =>
    match (line.toString.splitOn ";") with
    | [name, codes] =>
      if name.startsWith "#" then list
      else
        let text := (words codes).foldl (init := "") fun text code =>
          text.push (.ofNat ((hexadecimal? code).getD 0xfffd))
        list.insert name text
    | _ => list

def list : Thunk (Std.HashMap String String) := .mk fun _ => readList (include_str "glyphlist.txt")

/-- What the names of ZapfDingbats stand for. Fonts of other signs have the same names. -/
def dingbats : Thunk (Std.HashMap String String) := .mk fun _ => readList (include_str "zapfdingbats.txt")

def isDingbats (font : String) : Bool := (font.toLower.splitOn "dingbat").length > 1 || font == "D050000L"

/-- The text that a name spells out: `uni` and groups of four digits, or `u` and four to six. -/
def spelledText? (name : String) : Option String :=
  let letter? (digits : String) : Option Char := do
    let code ← hexadecimal? digits
    if code.isValidChar then some (.ofNat code) else none
  let digits := (name.drop 3).toString
  if name.startsWith "uni" && digits.length % 4 == 0 && digits.length > 0 then
    (List.range (digits.length / 4)).foldlM (init := "") fun text group => do
      return text.push (← letter? ((digits.drop (4 * group)).take 4).toString)
  else
    let digits := (name.drop 1).toString
    if name.startsWith "u" && 4 ≤ digits.length && digits.length ≤ 6 then
      (letter? digits).map String.singleton
    else none

/-- The parts of a glyph's name. Anything after a dot is a variant's name, and underscores join the parts of a ligature. -/
def parts (name : String) : List String :=
  match (name.splitOn ".").headD "" with
  | "" => []
  | base => base.splitOn "_"

/-- The text a glyph name stands for in a font, by Adobe's rules. -/
def toText? (name : String) (font : String := "") : Option String :=
  let known? (part : String) : Option String := if isDingbats font then dingbats.get[part]?.or list.get[part]? else list.get[part]?
  match parts name with
  | [] => none
  | parts => parts.foldlM (init := "") fun text part => ((known? part).or (spelledText? part)).map (text ++ ·)

end GlyphNames

end Pdf

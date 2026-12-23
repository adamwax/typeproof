import Pdf.Builder
import Tests.PdfFile
import Tests.PdfSupport
import Tests.TexLive

/-! Pages made by hand that together use all that the reader draws. -/

namespace Tests

open Pdf

/-- A page: what it shows, its content, and the other entries of its dictionary. One byte in `allowance` of its
picture may be far from what Poppler has. -/
structure Sheet where
  name : String
  content : String
  entries : String := ""
  allowance : Nat := 500

def lines : Sheet where
  name := "strokes"
  content := "10 w 0.1 0.2 0.5 RG
    0 J 0 j 20 250 m 60 280 l 100 250 l S
    1 J 1 j 120 250 m 160 280 l 200 250 l S
    2 J 2 j 220 250 m 250 280 l 280 250 l S
    0 J 0 j 1.5 M 20 215 m 60 235 l 100 215 l S 10 M
    4 w [20 10] 5 d 20 200 m 280 200 l S
    [15] 0 d 1 J 20 188 m 280 188 l S
    [0 9] 0 d 20 176 m 280 176 l S
    [] 0 d 12 w 30 160 m 30 160 l S 0 J
    3 w 120 215 60 25 re S
    1 w 200 215 m 220 245 250 245 270 215 c s
    q 1 0.5 0 0.3 200 60 cm 10 w 0 0 m 60 0 l 60 80 l S Q
    0 w 20 140 m 180 150 l S
    /Wide gs 20 100 m 60 120 l 100 100 l S"
  entries := "/Resources << /ExtGState << /Wide << /LW 9 /LC 1 /LJ 1 /ML 3 /D [[12 14] 3] >> >> >>"

def star : String := "0 40 m 23.5 -32.4 l -38 12.4 l 38 12.4 l -23.5 -32.4 l h"

def paths : Sheet where
  name := "paths and clips"
  content := s!"0.2 0.4 0.8 rg 0.8 0.1 0.1 RG 2 w
    q 1 0 0 1 60 240 cm {star} f* Q
    q 1 0 0 1 150 240 cm {star} f Q
    q 1 0 0 1 240 240 cm {star} B* Q
    q 1 0 0 1 60 150 cm {star} b* Q
    q 0.7 0.7 -0.7 0.7 150 150 cm {star} B Q
    q 1 0 0 1 240 150 cm {star} W* n 0 0.6 0 rg -40 -40 40 80 re f 0.9 0.6 0 rg 0 -40 40 80 re f Q
    20 20 m 40 80 80 80 100 20 c 20 40 60 40 v 90 90 110 100 y h f
    q 130 20 60 60 re 150 40 20 20 re W* n 1 0 0 rg 120 10 100 100 re f
    q 140 30 20 20 re W n 0 0 1 rg 120 10 100 100 re f Q 0 1 0 rg 175 65 30 30 re f Q
    0 0.6 0 rg 280 90 -40 -30 re f 240 20 30 -10 re f"

/-- Squares in rows of eight, each after the operators that choose its colour. -/
def squares (colors : List String) : String :=
  "\n".intercalate (colors.mapIdx fun index color => s!"q {color} {10 + 35 * (index % 8)} {265 - 35 * (index / 8)} 30 30 re f Q")

/-- Functions that turn one number, or two, into three. -/
def functions : Array Part :=
  let rising := "<< /FunctionType 2 /Domain [0 1] /C0 [0 0.2 1] /C1 [1 0.8 0] /N 2 >>"
  #[ stream 100 "/FunctionType 0 /Domain [0 1] /Range [0 1 0 1 0 1] /Size [4] /BitsPerSample 8"
      ⟨#[255, 0, 0, 0, 255, 0, 0, 0, 255, 128, 128, 0]⟩,
    stream 101 "/FunctionType 0 /Domain [0 1 0 1] /Range [0 1 0 1 0 1] /Size [3 2] /BitsPerSample 4 /Encode [2 0 0 1] \
      /Decode [0 1 1 0 0 0.5]" ⟨#[0xf0, 0x02, 0x40, 0xff, 0x08, 0x8f, 0xf1, 0x23, 0x4a]⟩,
    stream 102 "/FunctionType 4 /Domain [0 1 0 1] /Range [0 1 0 1 0 1]"
      "{ 2 copy add 2 div 3 1 roll exch sub abs exch dup 1 exch sub exch pop 0.25 add dup 1 gt { pop 1 } if 0.5 }".toUTF8,
    stream 103 "/FunctionType 4 /Domain [0 1] /Range [0 1 0 1 0 1] /Filter /ASCIIHexDecode"
      (hex "{ dup 0.5 lt { dup 2 mul exch 360 mul sin abs exch 0.2 } % the lower half
        { dup 1 index mul sqrt exch 9 mul cvi 3 mod 3 div 0.9 } ifelse }".toUTF8),
    part 104 s!"<< /FunctionType 3 /Domain [0 1] /Bounds [0.25 0.75] /Encode [0 1 1 0 0 0.5] /Functions [{rising}
      << /FunctionType 2 /Domain [0 1] /C0 [0 0 0] /C1 [1 1 1] /N 0.5 >> 100 0 R] >>",
    part 105 rising,
    part 106 "<< /FunctionType 2 /Domain [0 1] /C0 [0 0 0 0] /C1 [0.1 0.9 0.6 0.1] /N 1 >>",
    part 107 "<< /FunctionType 2 /Domain [0 1] /N 1 >>",
    stream 108 "/FunctionType 4 /Domain [0 1 0 1] /Range [0 1 0 1 0 1]"
      "{ 1 index 0.5 gt { 1 } { 2 } ifelse 2 index 2 index add 2 div exch 3 exch roll }".toUTF8,
    part 109 "<< /FunctionType 3 /Domain [0 1] /Bounds [0.2 0.4 0.6 0.8] /Encode [0 1 0 1 1 0 0.5 1 0 1]
      /Functions [105 0 R 105 0 R 105 0 R 105 0 R 105 0 R] >>" ]

/-- An ICC profile whose tags are given by their names and content. -/
def profile (space : String) (tags : List (String × ByteArray)) : ByteArray :=
  let number (value : Nat) : ByteArray := Builder.bigEndian value 4 .empty
  let zeros (count : Nat) : ByteArray := ⟨.replicate count 0⟩
  let start := 132 + 12 * tags.length
  let (index, contents) := tags.foldl (init := (number tags.length, ByteArray.empty)) fun (index, contents) (name, tag) =>
    let tag := tag ++ zeros ((4 - tag.size % 4) % 4)
    (index ++ name.toUTF8 ++ number (start + contents.size) ++ number tag.size, contents ++ tag)
  number (start + contents.size) ++ zeros 4 ++ number 0x02100000 ++ "mntr".toUTF8 ++ space.toUTF8 ++ "XYZ ".toUTF8 ++ zeros 12
    ++ "acsp".toUTF8 ++ zeros 28 ++ number 0xf6d6 ++ number 0x10000 ++ number 0xd32d ++ zeros 48 ++ index ++ contents

/-- Curves and colours as profiles hold them, numbers being in units of 1/65536. -/
def profileTag (kind : String) (numbers : List Nat) : ByteArray :=
  numbers.foldl (init := kind.toUTF8 ++ ⟨.replicate 4 0⟩) fun out value => Builder.bigEndian value 4 out

/-- A space with stronger colours than sRGB has, and a grey one that is darker. -/
def profiles : Array Part :=
  let curve := "curv".toUTF8 ++ ⟨#[0, 0, 0, 0, 0, 0, 0, 1, 2, 0x33]⟩
  let steps := "curv".toUTF8 ++ ⟨#[0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0x30, 0, 0xff, 0xff]⟩
  let wide := profile "RGB " [("rXYZ", profileTag "XYZ " [39960, 20389, 1276]), ("gXYZ", profileTag "XYZ " [13453, 41004, 3989]),
    ("bXYZ", profileTag "XYZ " [9777, 4143, 48796]), ("rTRC", curve), ("gTRC", steps), ("bTRC", curve)]
  let gray := profile "GRAY" [("kTRC", profileTag "para" [0x30000, 0x30000, 0xf000, 0x1000, 0x8000, 0x2000])]
  #[stream 112 "/N 3 /Alternate /DeviceRGB" wide, stream 113 "/N 1" gray, part 114 "[/ICCBased 112 0 R]"]

def colors : Sheet where
  name := "colour spaces"
  content := squares <| ["0.3 g", "1 0.5 0 rg", "0.9 0.1 0.2 0.1 k", "0 0 0 1 k", "1 1 0 0 k", "0 1 1 0 k", "0.2 0 0.8 0.5 k",
      "/DeviceCMYK cs", "/DeviceRGB cs 1 0 1 sc", "/Lab cs 60 40 20 sc",
      "/Lab cs 80 -50 50 sc", "/Lab cs 30 20 -60 sc", "/Spot cs", "/Spot cs 0.5 scn", "/Spot cs 0 scn", "/Pair cs 0.2 0.9 scn",
      "/Pair cs 1 0 scn", "/Grid cs 0.1 0.8 scn", "/Grid cs 0.6 0.3 scn", "/Table cs 0 sc", "/Table cs 1 sc", "/Table cs 3 sc",
      "/Tints cs 1 sc", "/Tints cs 2 sc"]
    ++ (["Samples", "Steps", "Program"].flatMap fun space => [0, 0.2, 0.45, 0.6, 0.8, 1].map fun value =>
      s!"/{space} cs {value} scn")
    ++ ["/Wide cs 0.2 0.8 0.3 sc", "/Wide cs 0.9 0.5 0.5 sc", "/Wide cs 0.1 0.3 0.7 sc", "/Dark cs 0.3 sc", "/Dark cs 0.7 sc"]
  entries := "/Resources << /ColorSpace << /Wide 114 0 R /Dark [/ICCBased 113 0 R]
    /Lab [/Lab << /WhitePoint [0.9505 1 1.089] /Range [-100 100 -100 100] >>]
    /Spot 110 0 R /Pair [/DeviceN [/One /Two] /DeviceRGB 102 0 R] /Grid [/DeviceN [/One /Two] /DeviceRGB 101 0 R]
    /Table [/Indexed /DeviceRGB 3 <ff0000 00ff00 0000ff 808080>] /Tints [/Indexed 110 0 R 2 <0080ff>]
    /Samples [/Separation /Three /DeviceRGB 100 0 R] /Steps [/Separation /Three /DeviceRGB 104 0 R]
    /Program [/Separation /Three /DeviceRGB 103 0 R] >> >>"

def gradients : Sheet where
  name := "gradients"
  content := "q 20 220 120 60 re W n /Slope sh Q
    q 160 220 120 60 re W n /Slant sh Q
    q 20 140 120 60 re W n /Ring sh Q
    q 160 140 120 60 re W n /Cone sh Q
    /Pattern cs /Turned scn 20 80 120 40 re f
    /Pattern CS /Turned SCN 6 w 170 85 100 30 re S
    q /Across SCN 1.6 0 0.5 0.6 182 94 cm 7 w 0 0 m 22 20 l 40 0 l S Q
    q 0.5 0 0 0.5 20 10 cm 0 0 240 120 re W n /Parts sh Q
    q 160 10 55 60 re W n /Ink sh Q q 225 10 55 60 re W n /Again sh Q"
  entries := "/Resources << /Shading <<
      /Slope << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [50 0 110 0] /Function 105 0 R >>
      /Slant << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [180 230 240 270] /Function 104 0 R /Extend [true true] >>
      /Ring << /ShadingType 3 /ColorSpace /DeviceRGB /Coords [80 170 5 80 170 28] /Function 105 0 R >>
      /Cone << /ShadingType 3 /ColorSpace /DeviceRGB /Coords [190 160 20 250 180 5] /Function 100 0 R /Extend [true true] >>
      /Parts << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [0 0 240 0] /Domain [0.2 0.9] /Function [107 0 R 107 0 R 107 0 R]
        /Extend [true true] >>
      /Ink << /ShadingType 2 /ColorSpace 110 0 R /Coords [160 0 280 0] /Function 107 0 R >>
      /Again << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [225 0 280 0] /Function 109 0 R >> >>
    /Pattern << /Turned << /PatternType 2 /Matrix [0.8 0.6 -0.6 0.8 40 20] /Shading
      << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [0 0 100 0] /Function 104 0 R /Extend [true true] >> >>
      /Across << /PatternType 2 /Shading << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [180 100 260 110] /Function 100 0 R
        /Extend [true true] >> >> >> >>"

/-- Meshes 1000 units wide and high, and functions of the place. -/
def meshes : Sheet where
  name := "meshes"
  content := "q 0.13 0 0 0.13 10 160 cm /Free sh Q q 0.13 0 0 0.13 160 160 cm /Rows sh Q
    q 0.08 0 0 0.08 10 60 cm /Curved sh Q q 0.08 0 0 0.08 110 60 cm /Inside sh Q q 0.08 0 0 0.08 210 60 cm /Mapped sh Q
    /Pattern cs /Backed scn 10 5 80 45 re 30 15 40 20 re f*
    q 100 5 40 45 re W n /Place sh Q q 145 5 40 45 re W n /Rolled sh Q q 0.5 g 200 5 80 45 re f /Turned sh Q"
  entries := "/Resources << /Shading << /Free 220 0 R /Rows 221 0 R /Curved 222 0 R /Inside 223 0 R /Mapped 224 0 R
      /Place << /ShadingType 1 /ColorSpace /DeviceRGB /Matrix [70 0 0 40 105 8] /Function 102 0 R >>
      /Rolled << /ShadingType 1 /ColorSpace /DeviceRGB /Matrix [35 0 0 40 148 8] /Function 108 0 R >>
      /Turned << /ShadingType 1 /ColorSpace /DeviceRGB /Domain [0 0.5 0 1] /Matrix [80 40 -20 30 220 10] /Function 101 0 R
        /BBox [205 10 270 45] >> >>
    /Pattern << /Backed << /PatternType 2 /Matrix [0.08 0 0 0.045 10 5] /Shading 225 0 R >> >> >>"

/-- The bits of a mesh, given where its points are and the numbers of its colours, all in bytes. -/
def meshParts : Array Part :=
  let mesh (number kind : Nat) (entries : String) (rows : List (List Nat × List (Nat × Nat) × List Nat)) : Part :=
    stream number s!"/ShadingType {kind} /ColorSpace /DeviceRGB /BitsPerCoordinate 12 /BitsPerComponent 8 {entries}" <|
      rows.foldl (init := .empty) fun out (flags, points, colors) =>
        let places : List (Nat × Nat) := points.flatMap fun (x, y) => [(x, 12), (y, 12)]
        out ++ packBits (flags.map (·, 8) ++ places ++ colors.map (·, 8)).toArray
  let square := [(0, 0), (0, 1400), (0, 2700), (0, 4095), (1400, 4095), (2700, 4095), (4095, 4095), (4095, 2700), (4095, 1400),
    (4095, 0), (2700, 0), (1400, 0)]
  let bent := [(300, 300), (0, 900), (700, 1400), (300, 2000), (700, 2600), (1300, 1700), (1900, 2100), (2300, 1500), (1500, 900),
    (1900, 200), (1400, 600), (900, 0)]
  let decode := "/Decode [0 1000 0 1000 0 1 0 1 0 1]"
  let corners := [255, 0, 0, 0, 255, 0, 0, 0, 255, 255, 255, 0]
  #[ mesh 220 4 s!"/BitsPerFlag 8 {decode}" [([0], [(200, 200)], [255, 0, 0]), ([0], [(2000, 200)], [0, 255, 0]),
      ([0], [(1000, 1900)], [0, 0, 255]), ([1], [(3000, 2100)], [255, 255, 0]), ([1], [(2300, 3900)], [0, 255, 255]),
      ([2], [(300, 3500)], [255, 0, 255]), ([0], [(3000, 300)], [0, 0, 0]), ([1], [(4000, 300)], [255, 255, 255]),
      ([2], [(3900, 1900)], [128, 128, 128])],
    mesh 221 5 s!"/VerticesPerRow 4 {decode}" ((List.range 12).map fun index =>
      let x := index % 4
      let y := index / 4
      ([], [(200 + 1200 * x + 100 * (y % 2), 300 + 1600 * y + 150 * (x % 2))], [85 * x, 127 * y, 255 - 60 * ((x + y) % 4)])),
    mesh 222 6 s!"/BitsPerFlag 8 {decode}" [([0], bent, corners),
      ([1], [(700, 3300), (1500, 3900), (2300, 3400), (2700, 3000), (2100, 2600), (2600, 2100), (2300, 2300), (2100, 2000)], [255, 0, 255, 0, 255, 255]),
      ([2], [(3000, 3200), (3500, 3500), (3900, 3300), (3600, 2500), (3900, 1900), (3700, 1400), (3300, 1600), (2900, 1200)], [255, 255, 255, 0, 0, 0])],
    mesh 223 7 s!"/BitsPerFlag 8 {decode}" [([0], square ++ [(2500, 2500), (1000, 3500), (3500, 3500), (3000, 800)], corners)],
    mesh 224 6 "/BitsPerFlag 8 /Decode [0 1000 0 1000 0 1] /Function 104 0 R" [([0], bent, [0, 255, 100, 200]),
      ([1], [(700, 3300), (1500, 3900), (2300, 3400), (2700, 3000), (2100, 2600), (2600, 2100), (2300, 2300), (2100, 2000)], [30, 90]),
      ([3], [(100, 3000), (200, 3500), (100, 3900), (900, 3900), (1300, 3700), (1200, 3600), (1000, 3500), (800, 3400)], [200, 0])],
    mesh 225 4 s!"/BitsPerFlag 8 /Background [0.8 0.9 0.6] {decode}" [([0], [(500, 500)], [255, 0, 0]), ([0], [(3500, 500)], [0, 255, 0]),
      ([0], [(2000, 4000)], [0, 0, 255])] ]

/-- Poppler paints each tile a whole number of pixels from the last, so that seams show between them. -/
def tiles : Sheet where
  name := "patterns"
  allowance := 100
  content := "/Pattern cs /Boxes scn 20 160 120 120 re f
    /Plain cs 0.8 0 0.2 /Bars scn 160 160 120 120 re f 0 0.4 0.8 /Bars scn 160 20 120 120 re f
    /Pattern cs /Turned scn 20 20 120 120 re f"
  entries := "/Resources << /ColorSpace << /Plain [/Pattern /DeviceRGB] >>
    /Pattern << /Boxes 120 0 R /Bars 121 0 R /Turned 122 0 R >> >>"

def patterns : Array Part := #[
  stream 120 "/PatternType 1 /PaintType 1 /TilingType 1 /BBox [0 0 20 20] /XStep 30 /YStep 24 /Resources << >>"
    "1 0 0 rg 0 0 10 10 re f 0 0 1 rg 10 10 10 10 re f".toUTF8,
  stream 121 "/PatternType 1 /PaintType 2 /TilingType 1 /BBox [0 0 20 20] /XStep 20 /YStep 20 /Resources << >>"
    "0 0 20 6 re f 4 w 10 6 m 10 20 l S".toUTF8,
  stream 122 "/PatternType 1 /PaintType 1 /TilingType 1 /BBox [0 0 40 40] /XStep 40 /YStep 40 /Matrix [0.8 0.6 -0.6 0.8 7 3]
    /Resources << /XObject << /Mark 123 0 R >> >>" "0.9 0.9 0.5 rg 0 0 40 40 re f /Mark Do".toUTF8,
  stream 123 "/Type /XObject /Subtype /Form /BBox [0 0 40 40]" "0 0.5 0 rg 10 10 20 12 re f".toUTF8 ]

/-- Samples of an image, each row from the top, packed as an image of so many bits holds them. -/
def samples (width height count bits : Nat) (value : (x y component : Nat) → Nat) : ByteArray :=
  (List.range height).foldl (init := .empty) fun out y =>
    out ++ packBits ((Array.range (width * count)).map fun index => (value (index / count) y (index % count), bits))

/-- An 8 by 6 image whose samples grow to the right and downwards. -/
def ramp (count bits : Nat) : ByteArray :=
  samples 8 6 count bits fun x y component => ((x + 2 * y * (component + 1) + component) * (2 ^ bits - 1) / 17) % 2 ^ bits

def image (number : Nat) (entries : String) (data : ByteArray) : Part :=
  stream number s!"/Type /XObject /Subtype /Image /Width 8 /Height 6 {entries}" data

def pictures : Array Part :=
  let mask := samples 8 6 1 1 fun x y _ => if (x + y) % 3 == 0 then 1 else 0
  let gray (number bits : Nat) := image number s!"/ColorSpace /DeviceGray /BitsPerComponent {bits}" (ramp 1 bits)
  #[ gray 130 1, gray 131 2, gray 132 4, gray 133 8, gray 134 16,
    image 135 "/ColorSpace /DeviceRGB /BitsPerComponent 8 /Interpolate true /Filter /FlateDecode" (compress (ramp 3 8)),
    image 136 "/ColorSpace /DeviceRGB /BitsPerComponent 4 /Filter /LZWDecode" (lzw (ramp 3 4) 1),
    image 137 "/ColorSpace /DeviceCMYK /BitsPerComponent 8" (ramp 4 8),
    image 138 "/ColorSpace [/Indexed /DeviceRGB 3 <ff0000 00ff00 0000ff ffff00>] /BitsPerComponent 2" (ramp 1 2),
    image 139 "/ColorSpace [/ICCBased 113 0 R] /BitsPerComponent 8 /Decode [1 0]" (ramp 1 8),
    image 140 "/ColorSpace /DeviceRGB /BitsPerComponent 8 /Decode [0 1 0.5 0 1 1]" (ramp 3 8),
    image 141 "/ImageMask true" mask, image 142 "/ImageMask true /Decode [1 0]" mask,
    image 143 "/ColorSpace 114 0 R /BitsPerComponent 8 /Mask 141 0 R" (ramp 3 8),
    image 144 "/ColorSpace /DeviceGray /BitsPerComponent 8 /Mask [60 160]" (ramp 1 8),
    image 145 "/ColorSpace /DeviceRGB /BitsPerComponent 8 /SMask 133 0 R" (ramp 3 8),
    image 146 "/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /FlateDecode /DecodeParms
      << /Predictor 15 /Colors 3 /Columns 8 >>" (compress (pngFilters (ramp 3 8) 24 3)),
    image 147 "/ColorSpace 110 0 R /BitsPerComponent 8" (ramp 1 8),
    stream 148 "/Type /XObject /Subtype /Image /Width 4 /Height 3 /ImageMask true" ⟨#[0x50, 0xa0, 0x50]⟩,
    image 149 "/ColorSpace /DeviceRGB /BitsPerComponent 8 /Mask 148 0 R" (ramp 3 8) ]

def images : Sheet where
  name := "images"
  content :=
    let place (index : Nat) : String := s!"{10 + 58 * (index % 5)} {250 - 48 * (index / 5)}"
    let numbers := (List.range 20).map (130 + ·)
    "0.8 0.9 1 rg 0 0 300 300 re f 0.7 0 0.3 rg " ++ "\n".intercalate (numbers.mapIdx fun index number =>
      s!"q 48 0 0 36 {place index} cm /P{number} Do Q")
    ++ " q 40 20 -20 40 40 5 cm BI /W 4 /H 4 /CS /RGB /BPC 8 /F /AHx ID
      ff0000 00ff00 0000ff ffff00 00ffff ff00ff 000000 ffffff ff0000 00ff00 0000ff ffff00 00ffff ff00ff 000000 ffffff> EI Q
      q 40 0 0 -40 100 50 cm BI /W 8 /H 8 /IM true /D [1 0] ID EI EI EI EI Q
      q 40 0 0 40 160 8 cm BI /W 2 /H 2 /CS [/I /RGB 1 <ff8000 0080ff>] /BPC 1 /F [/A85 /RL] ID !<E3%J,~> EI Q"
  entries := "/Resources << /XObject <<" ++ String.join ((List.range 20).map fun index => s!" /P{130 + index} {130 + index} 0 R")
    ++ " >> >>"

def forms : Sheet where
  name := "forms"
  content := "/Outer Do q 0.5 0.5 -0.5 0.5 200 20 cm /Outer Do Q 0 0 1 rg 250 250 20 20 re f"
  entries := "/Resources << /XObject << /Outer 150 0 R >> >>"

def formParts : Array Part := #[
  stream 150 "/Type /XObject /Subtype /Form /BBox [0 0 100 100] /Matrix [1 0 0.3 1 20 150]
    /Resources << /XObject << /Inner 151 0 R >> >>"
    "0.8 0.9 0.2 rg -50 -50 300 300 re f q 0.5 0 0 0.5 10 10 cm /Inner Do Q /Inner Do q 1 0 0 rg 90 90 40 40 re f".toUTF8,
  stream 151 "/Type /XObject /Subtype /Form /BBox [10 10 60 60]" "0.3 g 0 0 40 40 re f 4 w 60 10 m 10 60 l S".toUTF8 ]

def modes : List String := ["Normal", "Multiply", "Screen", "Overlay", "Darken", "Lighten", "ColorDodge", "ColorBurn",
  "HardLight", "SoftLight", "Difference", "Exclusion", "Hue", "Saturation", "Color", "Luminosity"]

def transparency : Sheet where
  name := "transparency"
  content := "0.9 0.6 0.2 rg 0 200 300 40 re f 0.2 0.3 0.7 rg 0 240 300 40 re f "
    ++ "\n".intercalate (modes.mapIdx fun index mode => s!"q /{mode} gs 0.4 0.7 0.5 rg {6 + 18 * index} 210 14 60 re f Q")
    ++ " q /Screen gs 1 0 0 rg 20 284 40 10 re f 0 1 0 rg 40 288 40 10 re f Q
      q /Difference gs 1 0 0 rg 120 284 40 10 re f 0 1 0 rg 140 288 40 10 re f Q
      0.7 g 0 0 300 18 re f /Apart Do /Among Do
      1 0 0 rg 20 140 50 40 re f q /Half gs 0 0 1 rg 0 0.5 0 RG 8 w 45 120 50 40 re B Q
      0.8 g 110 110 80 80 re f q /Half gs /Group Do Q
      0.8 g 200 110 80 80 re f q /Half gs /Loose Do Q
      q /Bright gs 1 0 0 rg 20 20 80 80 re f Q
      q /Shape gs 0 0.5 1 rg 110 20 80 80 re f /Off gs 0 0 0 rg 185 20 10 80 re f Q
      q /Lit gs 0 0.6 0 rg 200 20 80 80 re f Q"
  entries := "/Group << /S /Transparency /CS /DeviceRGB >> /Resources << /XObject << /Group 160 0 R /Loose 161 0 R
    /Apart 164 0 R /Among 165 0 R >> /ExtGState <<"
    ++ String.join (modes.map fun mode => s!" /{mode} << /BM /{mode} >>")
    ++ " /Half << /ca 0.5 /CA 0.5 >> /Bright << /SMask << /S /Luminosity /G 162 0 R >> >>
      /Shape << /SMask << /S /Alpha /G 163 0 R >> >> /Off << /SMask /None >>
      /Lit << /SMask << /S /Luminosity /G 163 0 R /BC [0.5] >> >> >> >>"

def groups : Array Part :=
  let form (number : Nat) (entries content : String) := stream number s!"/Type /XObject /Subtype /Form {entries}" content.toUTF8
  #[ form 160 "/BBox [110 110 190 190] /Group << /S /Transparency >>" "1 0 0 rg 120 120 40 40 re f 0 1 0 rg 140 140 40 40 re f",
    form 161 "/BBox [200 110 280 190]" "1 0 0 rg 210 120 40 40 re f 0 1 0 rg 230 140 40 40 re f",
    form 162 "/BBox [0 0 300 300] /Group << /S /Transparency /CS /DeviceGray >> /Resources << /Shading << /Fade
      << /ShadingType 2 /ColorSpace /DeviceGray /Coords [20 0 100 0] /Function 107 0 R >> >> >>" "/Fade sh",
    form 163 "/BBox [0 0 300 300] /Group << /S /Transparency /CS /DeviceGray >>"
      "1 g 130 40 40 40 re f 0.2 g 210 30 30 30 re f 1 g 240 60 30 30 re f",
    form 164 "/BBox [0 0 150 18] /Group << /S /Transparency /I true >>"
      "/Difference gs 1 0 0 rg 5 2 100 10 re f 0 1 0 rg 45 6 100 10 re f",
    form 165 "/BBox [150 0 300 18] /Group << /S /Transparency >>"
      "/Difference gs 1 0 0 rg 155 2 100 10 re f 0 1 0 rg 195 6 100 10 re f" ]

def notes : Sheet where
  name := "annotations"
  content := "0.9 g 0 0 300 300 re f"
  entries := "/Annots [" ++ String.join ((List.range 7).map fun index => s!" {170 + index} 0 R") ++ " ]"

def annotations : Array Part :=
  let note (number : Nat) (entries : String) := part number s!"<< /Type /Annot {entries} >>"
  #[ note 170 "/Subtype /Stamp /Rect [20 200 120 280] /AP << /N 180 0 R >>",
    note 171 "/Subtype /Stamp /Rect [140 200 280 280] /AP << /N 181 0 R >>",
    note 172 "/Subtype /Widget /FT /Btn /Rect [20 140 60 180] /AS /On /AP << /N << /On 180 0 R /Off 181 0 R >> >>",
    note 173 "/Subtype /Widget /FT /Btn /Rect [80 140 120 180] /AS /Off /AP << /N << /On 180 0 R >> >>",
    note 174 "/Subtype /Stamp /Rect [140 140 180 180] /F 2 /AP << /N 180 0 R >>",
    note 175 "/Subtype /Link /Rect [20 80 120 120] /Border [0 0 0] /C [1 0 0] /Dest [10 0 R /Fit]",
    note 176 "/Subtype /Popup /Rect [20 20 120 60] /AP << /N 180 0 R >>",
    stream 180 "/Type /XObject /Subtype /Form /BBox [0 0 50 50]" "1 0 0 rg 0 0 25 25 re f 0 0 1 rg 25 25 40 40 re f".toUTF8,
    stream 181 "/Type /XObject /Subtype /Form /BBox [0 0 50 50] /Matrix [0 1 -1 0 0 0]"
      "0 0.6 0 rg 0 0 25 25 re f 0 g 25 25 20 10 re f".toUTF8 ]

def layered : Sheet where
  name := "layers"
  content :=
    let square (index : Nat) (layer : String) : String :=
      s!"/OC /{layer} BDC 0.8 g {10 + 45 * (index % 6)} {240 - 45 * (index / 6)} 40 40 re f EMC\n"
    String.join (["Shown", "Hidden", "Either", "Both", "Neither", "Lacking", "Not", "Mixed", "Single", "Empty"].mapIdx square)
      ++ "/OC /Hidden BDC /Span << /Lang (en) >> BDC 1 0 0 rg 10 100 80 60 re f EMC 100 100 80 60 re f
        q 0 0 1 rg 2 0 0 1 0 0 cm 5 5 m EMC Q 0 0.5 0 rg 200 100 80 60 re f
        /OC /Shown BDC /Named Do /OC /Hidden BDC /Named Do EMC EMC /Tag BMC /Layered Do EMC
        /OC /Hidden BDC BT /F 20 Tf 120 60 Td (hidden) Tj EMC (seen) Tj ET"
  entries := "/Annots [<< /Type /Annot /Subtype /Stamp /Rect [220 10 250 40] /OC 211 0 R /AP << /N 180 0 R >> >>
      << /Type /Annot /Subtype /Stamp /Rect [260 10 290 40] /OC 210 0 R /AP << /N 180 0 R >> >>]
    /Resources << /Font << /F << /Type /Font /Subtype /Type1 /BaseFont /Helvetica >> >>
    /XObject << /Named 212 0 R /Layered 213 0 R >> /Properties << /Shown 210 0 R /Hidden 211 0 R
      /Either << /Type /OCMD /OCGs [210 0 R 211 0 R] >> /Both << /Type /OCMD /OCGs [210 0 R 211 0 R] /P /AllOn >>
      /Neither << /Type /OCMD /OCGs [210 0 R 211 0 R] /P /AllOff >> /Lacking << /Type /OCMD /OCGs [210 0 R 211 0 R] /P /AnyOff >>
      /Not << /Type /OCMD /VE [/Not 211 0 R] >> /Mixed << /Type /OCMD /VE [/And 210 0 R [/Or 211 0 R [/Not 210 0 R]]] >>
      /Single << /Type /OCMD /OCGs 211 0 R >> /Empty << /Type /OCMD >> >> >>"

def layers : Array Part := #[
  part 210 "<< /Type /OCG /Name (Shown) >>", part 211 "<< /Type /OCG /Name (Hidden) >>",
  stream 212 "/Type /XObject /Subtype /Form /BBox [0 0 40 40] /Matrix [1 0 0 1 10 40]" "0 0.6 0.6 rg 0 0 40 40 re f".toUTF8,
  stream 213 "/Type /XObject /Subtype /Form /BBox [0 0 40 40] /Matrix [1 0 0 1 60 40] /OC 211 0 R" "0 0 40 40 re f".toUTF8 ]

/-- Text in fonts of every kind. `compact` and `trueType` say whether there is an OpenType font with compact
outlines, and a TrueType font, at hand. -/
def text (compact trueType : Bool) : Sheet where
  name := "text"
  content := "BT /Plain 14 Tf 10 280 Td (Standard \\(font\\) \\101\\102) Tj ET
    BT /Bitmap 20 Tf 180 280 Td 0 0 1 rg (aba) Tj ET 0 g "
    ++ (if compact then "BT /Compact 16 Tf 10 255 Td (Compact) Tj 3 Tc ( wide) Tj 0 Tc 10 Tw 0 -18 TD (a b c) Tj T* 0 Tw 70 Tz (narrow) Tj
        100 Tz 5 Ts (up) Tj -5 Ts (down) Tj 0 Ts 24 TL (next) ' 2 1 (a b) \" [(k) 200 (e) -500 (r) 80 (n)] TJ ET
      0.3 w 1 0 0 RG BT /Compact 30 Tf 150 250 Td 1 Tr (AB) Tj 2 Tr (CD) Tj 3 Tr (EF) Tj ET
      q BT /Compact 40 Tf 150 200 Td 7 Tr (CLIP) Tj ET 0 0.6 0 rg 150 190 100 25 re f 0.9 0.5 0 rg 150 215 100 30 re f Q
      BT 0 Tr 0.9 0.2 -0.2 0.9 150 160 Tm /Coded 18 Tf <002200230024002500260027> Tj ET
      BT /Down 18 Tf 275 290 Td [<00220023> 300 <0024> -200 <0025>] TJ 2 Tc 3 Ts <00260027> Tj 0 Tc 0 Ts
        0.9 -0.3 0.3 0.9 235 150 Tm <002200230024> Tj ET "
      else "")
    ++ (if trueType then "BT /True 20 Tf 10 110 Td (TrueType) Tj ET BT /TrueCoded 20 Tf 10 80 Td <000100020003> Tj ET " else "")
    ++ "BT /Bitmap 30 Tf 10 30 Td 1 0 0 rg (bab) Tj ET
      1 w 0 0 1 RG BT /Points 24 Tf 130 30 Td 1 Tr (ln) Tj 0 Tr (stz) Tj 2 Tr (u) Tj 3 Tr (l) Tj ET"
  entries := "/Resources << /Font << /Plain << /Type /Font /Subtype /Type1 /BaseFont /Helvetica >> /Bitmap 190 0 R
    /Points << /Type /Font /Subtype /Type1 /BaseFont /ZapfDingbats >>"
    ++ (if compact then " /Compact 191 0 R /Coded 192 0 R /Down 202 0 R" else "") ++ (if trueType then " /True 193 0 R /TrueCoded 194 0 R" else "")
    ++ " >> >>"

/-- Fonts for the page of text, given an OpenType and a TrueType font. -/
def fontParts (compact trueType : Option ByteArray) : Array Part :=
  let widths := " ".intercalate (List.replicate 95 "600")
  let simple (number descriptor : Nat) (subtype : String) := part number s!"<< /Type /Font /Subtype /{subtype} /BaseFont /Test
    /FirstChar 32 /LastChar 126 /Widths [{widths}] /Encoding /WinAnsiEncoding /FontDescriptor {descriptor} 0 R >>"
  let coded (number descriptor : Nat) (subtype encoding more : String) := part number s!"<< /Type /Font /Subtype /Type0 /BaseFont /Test
    /Encoding /{encoding} /DescendantFonts [<< /Type /Font /Subtype /{subtype} /BaseFont /Test /DW 700 /W [34 [650 620] 36 37 800]
    /CIDSystemInfo << /Registry (Adobe) /Ordering (Identity) /Supplement 0 >> /FontDescriptor {descriptor} 0 R {more} >>] >>"
  let descriptor (number file : Nat) (key : String) := part number s!"<< /Type /FontDescriptor /FontName /Test /Flags 32
    /FontBBox [-200 -300 1200 1000] /ItalicAngle 0 /Ascent 800 /Descent -200 /CapHeight 700 /StemV 80 /{key} {file} 0 R >>"
  let program (number : Nat) (entries : String) (data : ByteArray) := stream number s!"/Filter /FlateDecode {entries}" (compress data)
  #[ part 190 "<< /Type /Font /Subtype /Type3 /FontBBox [0 0 10 10] /FontMatrix [0.1 0 0 0.1 0 0] /FirstChar 97 /LastChar 98
      /Widths [8 10] /Encoding << /Type /Encoding /Differences [97 /shape /picture] >>
      /CharProcs << /shape 195 0 R /picture 196 0 R >> /Resources << /XObject << /Mask 141 0 R >> >> >>",
    stream 195 "" "8 0 0 0 7 7 d1 0 0 m 7 0 l 3.5 7 l h f".toUTF8,
    stream 196 "" "10 0 d0 0 0.7 0 rg 0 0 4 9 re f q 5 0 0 8 4 0 cm 0.8 0 0.8 rg /Mask Do Q".toUTF8 ]
  ++ compact.elim #[] (fun data => #[simple 191 197 "Type1", coded 192 197 "CIDFontType0" "Identity-H" "",
    coded 202 197 "CIDFontType0" "Identity-V" "/DW2 [800 -900] /W2 [35 [-700 300 750 -1100 250 900] 37 37 -800 350 700]", descriptor 197 198 "FontFile3",
    program 198 "/Subtype /OpenType" data])
  ++ trueType.elim #[] fun data => #[simple 193 199 "TrueType", coded 194 199 "CIDFontType2" "Identity-H" "/CIDToGIDMap 201 0 R",
    descriptor 199 200 "FontFile2", program 200 s!"/Length1 {data.size}" data, stream 201 "" ⟨#[0, 0, 0, 40, 0, 41, 0, 42]⟩]

/-- What every page uses, and the ink that several colour spaces are made of. -/
def sharedParts : Array Part :=
  functions.push (part 110 "[/Separation /Ink /DeviceCMYK 106 0 R]") ++ profiles ++ patterns ++ pictures ++ formParts ++ groups ++ annotations ++ layers ++ meshParts

/-- A file with all pages, and those pages. -/
def featureBook : IO (ByteArray × Array Sheet) := do
  let compact ← (← texLiveFiles).read "lmroman10-regular.otf"
  let path := (← texLive) / "doc/pdftex/tests/18-ttf2afm-bug/SourceCodePro-Regular-working.ttf"
  let trueType ← if ← path.pathExists then some <$> IO.FS.readBinFile path else pure none
  let sheets := #[lines, paths, colors, gradients, meshes, tiles, images, forms, transparency, notes, layered,
    text compact.isSome trueType.isSome]
  let parts := (book (sheets.map fun sheet => (sheet.content, sheet.entries))).map fun (number, body) =>
    if number == 1 then part 1 "<< /Type /Catalog /Pages 2 0 R /OCProperties << /OCGs [210 0 R 211 0 R] /D << /OFF [211 0 R] >> >> >>"
    else (number, body)
  return (fileOf (parts ++ sharedParts ++ fontParts compact trueType), sheets)

end Tests

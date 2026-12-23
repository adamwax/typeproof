import Font.Tfm.PlToTf
import Tests.PdfSupport
import Tex.Engine.Run

/-!
Virtual fonts that say something else than the metrics do. All fonts are made here, and the lines are those that TeX Live's `pdftex`
writes about them.
-/

open Tests Tex

/-- The metrics of a font. The widths of its characters are parts of the design size. -/
def metrics (checksum : Nat) (designSize : String) (widths : List (Char × String)) : ByteArray :=
  (Font.plToTf (s!"(CHECKSUM H {String.ofList (Nat.toDigits 16 checksum)}) (DESIGNSIZE R {designSize})"
    ++ String.join (widths.map fun (letter, width) => s!" (CHARACTER C {letter} (CHARWD R {width}))")).toUTF8).tfm

/-- The bytes of a number, the highest first. -/
def bytesOf (count value : Nat) : ByteArray :=
  ⟨(Array.range count).map fun i => (value >>> (8 * (count - 1 - i))).toUInt8⟩

/-- Hundredths in units of 2⁻²⁰. -/
def fixed (hundredths : Nat) : Nat := (hundredths * 2 ^ 20 + 50) / 100

/-- What a virtual font says about another one that it takes characters from. Both sizes are in hundredths, and `size` is a multiple
of the virtual font's own. -/
structure LocalFont where
  name : String
  checksum : Nat := 0
  size : Nat := 100
  designSize : Nat := 1000

/-- A virtual font whose characters show nothing. Their widths are in hundredths, too. -/
def virtual (checksum designSize : Nat) (fonts : List LocalFont) (widths : List (Char × Nat)) : ByteArray :=
  let fonts := fonts.zipIdx.map fun (font, number) =>
    bytesOf 1 243 ++ bytesOf 1 number ++ bytesOf 4 font.checksum ++ bytesOf 4 (fixed font.size) ++ bytesOf 4 (fixed font.designSize)
      ++ bytesOf 2 font.name.length ++ font.name.toUTF8
  let characters := widths.map fun (letter, width) => bytesOf 2 letter.toNat ++ bytesOf 3 (fixed width)
  let start := bytesOf 3 0xf7ca00 ++ bytesOf 4 checksum ++ bytesOf 4 (fixed designSize)
  (fonts ++ characters).foldl (· ++ ·) start ++ bytesOf 1 248

def fonts : List (String × ByteArray) := [
  ("plain.tfm", metrics 1111 "10" [('a', ".5")]),
  ("tiny.tfm", metrics 2222 "5" [('a', ".5")]),
  ("open.tfm", metrics 0 "10" [('a', ".5")]),
  ("some.tfm", metrics 3333 "10" [('a', ".5"), ('b', ".25"), ('c', "1")]),
  ("some.vf", virtual 3334 1000 [{ name := "plain", checksum := 1112 },
    { name := "tiny", checksum := 2222, size := 80, designSize := 600 },
    { name := "tiny", checksum := 2223, size := 90, designSize := 500 }, { name := "open", checksum := 4444 }]
    [('a', 50), ('b', 26), ('c', 150)]),
  ("tall.tfm", metrics 5555 "12" [('a', ".5")]),
  ("tall.vf", virtual 5555 1000 [{ name := "lost" }, { name := "plain", checksum := 1111 }] [('a', 50)]),
  ("all.tfm", metrics 6666 "10" [('a', ".5")]),
  ("all.vf", virtual 6667 1100 [{ name := "plain", checksum := 1112, designSize := 1100 }] [('a', 60)]),
  ("fewer.tfm", metrics 7777 "10" [('a', ".5"), ('c', ".5")]),
  ("fewer.vf", virtual 7777 1000 [] [('a', 60), ('b', 50), ('c', 60)]) ]

/-- Documents, and what has to be in their logs. -/
def cases : List (String × String × List String) := [
  ("a font is compared when its first character comes",
    "\\font\\some=some \\font\\tall=tall at 20pt \\font\\plain=plain
\\count0=1 \\shipout\\hbox{\\plain a}
\\count0=2 \\shipout\\hbox{\\some a}
\\count0=3 \\shipout\\hbox{\\some b}
\\count0=4 \\shipout\\hbox{\\tall a}
\\count0=5 \\shipout\\hbox{\\tall a\\some c}",
    ["[1] [2
checksum mismatch in font some.vf ignored
checksum mismatch in local font plain in virtual font some.vf ignored.
design size mismatch in local font tiny in virtual font some.vf ignored.
checksum mismatch in local font tiny in virtual font some.vf ignored.
character width mismatch in font some.vf ignored
character width mismatch in font some.vf ignored] [3] [4
design size mismatch in font tall.vf ignored
! Font \\csname\\endcsname=lost at 20.0pt not loadable: Metric (TFM) file not fou
nd.
l.5 \\count0=4 \\shipout\\hbox{\\tall a}
", "\n] [5] )"]),
  ("all that can differ comes in this order", "\\font\\all=all \\shipout\\hbox{\\all a}", ["[0
checksum mismatch in font all.vf ignored
design size mismatch in font all.vf ignored
checksum mismatch in local font plain in virtual font all.vf ignored.
design size mismatch in local font plain in virtual font all.vf ignored.
character width mismatch in font all.vf ignored] )"]),
  ("a character without metrics ends the job", "\\font\\fewer=fewer \\shipout\\hbox{\\fewer a}", ["[0
character width mismatch in font fewer.vf ignored
! pdfTeX error (fewer.vf): invalid character code.
"]),
  ("a DVI file needs no virtual fonts", "\\pdfoutput=0 \\font\\all=all \\shipout\\hbox{\\all a}", ["[0] )"]) ]

/-- Typesets a text, and returns the log. -/
def logOf (text : String) : IO String := do
  let text := "\\catcode`\\{=1 \\catcode`\\}=2 \\pdfoutput=1 " ++ text ++ "\\end"
  let log ← IO.mkRef ByteArray.empty
  let job : Engine.Job := {
    config := { initex := true }
    files := {
      read := fun name => return if name == "text.tex" then some text.toUTF8 else fonts.lookup name
      write := fun name bytes => if name == "text.log" then log.set bytes else return }
    terminal := { write := fun _ => return, readLine := return none }
    firstLine? := some "*text.tex".toUTF8
    interaction? := some Engine.nonstopMode
    writePdf? := some fun _ => return (.empty, #[]) }
  discard job.run
  return String.fromUTF8! (← log.get)

def main : IO UInt32 := runTests do
  for (name, text, parts) in cases do
    let log ← logOf text
    check name (parts.all (log.contains ·)) log

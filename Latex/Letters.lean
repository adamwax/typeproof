import Std.Data.HashMap
import Web.Text

/-! Letters with accents, as TeX writes them and as Unicode has them. -/

namespace Latex

/-- For the name of each accent, the letters that have it: each letter without it and then with it. -/
private def accents : List (Char × String) := [
  ('\'', "AÁaáCĆcćEÉeéGǴgǵIÍiíLĹlĺNŃnńOÓoóRŔrŕSŚsśUÚuúYÝyýZŹzź"),
  ('`', "AÀaàEÈeèIÌiìNǸnǹOÒoòUÙuù"),
  ('^', "AÂaâCĈcĉEÊeêGĜgĝHĤhĥIÎiîJĴjĵOÔoôSŜsŝUÛuûWŴwŵYŶyŷ"),
  ('"', "AÄaäEËeëIÏiïOÖoöUÜuüYŸyÿ"),
  ('~', "AÃaãIĨiĩNÑnñOÕoõUŨuũ"),
  ('=', "AĀaāEĒeēIĪiīOŌoōUŪuū"),
  ('.', "CĊcċEĖeėGĠgġIİZŻzż"),
  ('u', "AĂaăEĔeĕGĞgğIĬiĭOŎoŏUŬuŭ"),
  ('v', "AǍaǎCČcčDĎdďEĚeěGǦgǧLĽlľNŇnňOǑoǒRŘrřSŠsšTŤtťZŽzž"),
  ('H', "OŐoőUŰuű"),
  ('c', "CÇcçEȨeȩGĢgģKĶkķLĻlļNŅnņRŖrŗSŞsşTŢtţ"),
  ('k', "AĄaąEĘeęIĮiįOǪoǫUŲuų"),
  ('r', "AÅaåUŮuů")]

/-- Letters that TeX writes with a command, and how they are written without them. -/
private def specials : List (String × String × String) := [
  ("ss", "ß", "ss"), ("ae", "æ", "ae"), ("AE", "Æ", "AE"), ("oe", "œ", "oe"), ("OE", "Œ", "OE"), ("aa", "å", "a"),
  ("AA", "Å", "A"), ("o", "ø", "o"), ("O", "Ø", "O"), ("l", "ł", "l"), ("L", "Ł", "L"), ("i", "ı", "i"),
  ("j", "ȷ", "j"), ("dj", "đ", "d"), ("DJ", "Đ", "D"), ("dh", "ð", "d"), ("DH", "Ð", "D"), ("th", "þ", "th"),
  ("TH", "Þ", "TH")]

private def pairs : List Char → List (Char × Char)
  | letter :: accented :: rest => (letter, accented) :: pairs rest
  | _ => []

private def withAccents : Std.HashMap (Char × Char) Char :=
  .ofList (accents.flatMap fun (accent, letters) =>
    (pairs letters.toList).map fun (letter, accented) => ((accent, letter), accented))

private def plain : Std.HashMap Char String :=
  .ofList <| accents.flatMap (fun (_, letters) =>
    (pairs letters.toList).map fun (letter, accented) => (accented, String.singleton letter)) ++
    specials.filterMap fun (_, special, letters) => special.toList.head?.map (·, letters)

/-- A letter under an accent of TeX, such as `é` for `'` and `e`. -/
def withAccent? (accent letter : Char) : Option Char := withAccents[(accent, letter)]?

/-- Whether a command puts an accent on the letter after it. -/
def isAccent (name : String) : Bool := accents.any fun (accent, _) => name == String.singleton accent

/-- The letter that a command stands for, such as `ø` for `\o`. -/
def special? (name : String) : Option String := (specials.lookup name).map (·.1)

/-- Greek letters whose capitals are somewhere else than those of the others. -/
private def greek : List (Char × Char) := pairs "ςΣάΆέΈήΉίΊόΌύΎώΏ".toList

/-- The capital for a small letter of the Latin, the Greek and the Cyrillic script. A letter that has none stays. -/
def capital (letter : Char) : Char :=
  let code := letter.toNat
  let isWithin (first last : Nat) : Bool := first ≤ code && code ≤ last
  -- In these, each capital comes right before its small letter.
  let isPaired := isWithin 0x100 0x12F || isWithin 0x132 0x137 || isWithin 0x14A 0x177 || isWithin 0x460 0x52F
  if code < 0x80 then letter.toUpper
  else if isWithin 0x370 0x3FF then (greek.lookup letter).getD (if isWithin 0x3B1 0x3C9 then .ofNat (code - 0x20) else letter)
  else if isWithin 0xE0 0xFE && letter != '÷' || isWithin 0x430 0x44F then .ofNat (code - 0x20)
  else if isWithin 0x450 0x45F then .ofNat (code - 0x50)
  else if isPaired && code % 2 == 1 || (isWithin 0x139 0x148 || isWithin 0x179 0x17E) && code % 2 == 0 then .ofNat (code - 1)
  else letter

/-- Text for comparing with what someone types: in small letters and without accents. -/
def folded (text : String) : String :=
  if Web.Text.scan text (0x80 ≤ ·) 0 < text.utf8ByteSize then
    text.foldl (init := "") fun out c =>
      match if c.toNat < 0x80 then none else plain[c]? with
      | some letters => out ++ letters.toLower
      | none => out.push c.toLower
  else text.toLower

end Latex

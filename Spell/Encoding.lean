/-!
# Encodings

An affix file names the encoding that it and its word list have. Most have UTF-8, which stays as it is. The others have one
byte for each character, and are turned into UTF-8 first.
-/

namespace Spell

inductive Encoding where
  | utf8
  /-- Bytes from 0xA0 stand for these characters, and the others for themselves. -/
  | oneByte (upperHalf : Array Char)

namespace Encoding

private def latin1 : Encoding := .oneByte (Array.ofFn (n := 96) fun k => .ofNat (0xA0 + k))

private def latin2 : Encoding := .oneByte
  "\u00A0Ą˘Ł¤ĽŚ§¨ŠŞŤŹ\u00ADŽŻ°ą˛ł´ľśˇ¸šşťź˝žżŔÁÂĂÄĹĆÇČÉĘËĚÍÎĎĐŃŇÓÔŐÖ×ŘŮÚŰÜÝŢßŕáâăäĺćçčéęëěíîďđńňóôőö÷řůúűüýţ˙".toList.toArray

private def greek : Encoding := .oneByte
  "\u00A0‘’£€₯¦§¨©ͺ«¬\u00AD\uFFFD―°±²³΄΅Ά·ΈΉΊ»Ό½ΎΏΐΑΒΓΔΕΖΗΘΙΚΛΜΝΞΟΠΡ\uFFFDΣΤΥΦΧΨΩΪΫάέήίΰαβγδεζηθικλμνξοπρςστυφχψωϊϋόύώ\uFFFD".toList.toArray

private def latin9 : Encoding := .oneByte
  "\u00A0¡¢£€¥Š§š©ª«¬\u00AD®¯°±²³Žµ¶·ž¹º»ŒœŸ¿ÀÁÂÃÄÅÆÇÈÉÊËÌÍÎÏÐÑÒÓÔÕÖ×ØÙÚÛÜÝÞßàáâãäåæçèéêëìíîïðñòóôõö÷øùúûüýþÿ".toList.toArray

/-- The encodings that dictionaries have, by the names that they give them. -/
def ofName? : String → Option Encoding
  | "UTF-8" => some utf8
  | "ISO8859-1" => some latin1
  | "ISO8859-2" => some latin2
  | "ISO8859-7" => some greek
  | "ISO8859-15" => some latin9
  | _ => none

/-- Turns a file into UTF-8. -/
def decode : Encoding → ByteArray → ByteArray
  | utf8, bytes => bytes
  | oneByte upperHalf, bytes =>
    (bytes.foldl (init := "") fun text byte =>
      text.push (if byte < 0xA0 then .ofNat byte.toNat else upperHalf.getD (byte.toNat - 0xA0) '\uFFFD')).toUTF8

end Encoding

end Spell

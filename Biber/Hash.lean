import Tex.PdfTeX.Md5

/-!
# Hashes

Names, copies of entries and first letters go into the reference list as MD5 checksums, so that they can be parts of macros.
-/

namespace Biber

/-- The MD5 checksum of a text in hexadecimal. -/
def hash (text : String) : String :=
  let digit (n : UInt8) : Char := if n < 10 then .ofNat (48 + n.toNat) else .ofNat (87 + n.toNat)
  (Tex.PdfTex.md5 text.toUTF8).foldl (init := "") fun digits byte => (digits.push (digit (byte >>> 4))).push (digit (byte &&& 15))

end Biber

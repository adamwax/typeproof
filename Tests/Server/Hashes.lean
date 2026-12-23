import Store.Sha1
import Net.Base64
import Store.Hex
import Store.Password
import Tests.Server.Check

namespace Tests.Server

open Store (toHex sha256 hmacSha256 pbkdf2)

private def bytes (count : Nat) (byte : UInt8) : ByteArray :=
  ⟨Array.replicate count byte⟩

private def unhex (s : String) : ByteArray :=
  let digit (c : Char) : UInt8 :=
    if c.isDigit then c.toUInt8 - '0'.toUInt8 else c.toLower.toUInt8 - 'a'.toUInt8 + 10
  let rec pairs : List Char → List UInt8
    | high :: low :: rest => (digit high <<< 4 ||| digit low) :: pairs rest
    | _ => []
  ⟨(pairs s.toList).toArray⟩

private def repeated (count : Nat) (s : String) : ByteArray :=
  (String.join (List.replicate count s)).toUTF8

/-- RFC 6234 §8.5, the SHA-256 tests 1 to 4, 6, 8 and 10. -/
private def sha256Vectors : List (ByteArray × String) := [
  ("abc".toUTF8, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8,
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
  (bytes 1000000 0x61, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
  (repeated 80 "01234567", "594847328451bdfa85056225462cc1d867d877fb388df0ce35f25ab5562bfbb5"),
  (bytes 1 0x19, "68aa2e2ee5dff96e3355e6c7ee373e3d6a4e17f75f9518d843709c0c9bc3e3d4"),
  (unhex "e3d72570dcdd787ce3887ab2cd684652",
    "175ee69b02ba9b58e2b0a5fd13819cea573f3940a94f825128cf4209beabb4e8"),
  (unhex ("8326754e2277372f4fc12b20527afef04d8a056971b11ad57123a7c137760000" ++
      "d7bef6f3c1f7a9083aa39d810db310777dab8b1e7f02b84a26c773325f8b2374" ++
      "de7a4b5a58cb5c5cf35bcee6fb946e5bd694fa593a8beb3f9d6592ecedaa66ca" ++
      "82a29d0c51bcf9336230e5d784e4c0a43f8d79a30a165cbabe452b774b9c7109" ++
      "a97d138f129228966f6c0adc106aad5a9fdd30825769b2c671af6759df28eb39" ++ "3d54d6"),
    "97dbca7df46d62c8a422c941dd7e835b8ad3361763f7e9b2d95f4f0da6e1ccbc")]

/-- RFC 4231 §4, HMAC-SHA-256. Test case 5 publishes only the first 128 bits. -/
private def hmacVectors : List (ByteArray × ByteArray × String) := [
  (bytes 20 0x0b, "Hi There".toUTF8,
    "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
  ("Jefe".toUTF8, "what do ya want for nothing?".toUTF8,
    "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
  (bytes 20 0xaa, bytes 50 0xdd,
    "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"),
  (unhex "0102030405060708090a0b0c0d0e0f10111213141516171819", bytes 50 0xcd,
    "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"),
  (bytes 20 0x0c, "Test With Truncation".toUTF8, "a3b6167473100ee06e0c796c2955552b"),
  (bytes 131 0xaa, "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8,
    "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"),
  (bytes 131 0xaa, ("This is a test using a larger than block-size key and a larger than " ++
      "block-size data. The key needs to be hashed before being used by the HMAC algorithm.").toUTF8,
    "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2")]

/-- RFC 7914 §11, PBKDF2-HMAC-SHA-256 with a 64-byte key. -/
private def pbkdf2Vectors : List (String × String × Nat × String) := [
  ("passwd", "salt", 1,
    "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc" ++
    "49ca9cccf179b645991664b39d77ef317c71b845b1e30bd509112041d3a19783"),
  ("Password", "NaCl", 80000,
    "4ddcd8f60b98be21830cee5ef22701f9641a4418d04c0414aeff08876b34ab56" ++
    "a1d425a1225833549adb841b51c9b3176a272bdebba1d078478f62b397f33c8d")]

/-- RFC 3174 §7.3. -/
private def sha1Vectors : List (ByteArray × String) := [
  ("abc".toUTF8, "a9993e364706816aba3e25717850c26c9cd0d89d"),
  ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8,
    "84983e441c3bd26ebaae4aa1f95129e5e54670f1"),
  (bytes 1000000 0x61, "34aa973cd4c4daa4f61eeb2bdbad27316534016f"),
  (repeated 80 "01234567", "dea356a2cddd90c7a7ecedc5ebb563934f460452")]

/-- RFC 4648 §10. -/
private def base64Vectors : List (String × String) := [
  ("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"),
  ("foob", "Zm9vYg=="), ("fooba", "Zm9vYmE="), ("foobar", "Zm9vYmFy")]

def hashes : Checks Unit := do
  for (message, expected) in sha256Vectors, i in [1:100] do
    checkEq s!"SHA-256, RFC 6234 vector {i}" (toHex (sha256 message)) expected
  for (key, message, expected) in hmacVectors, i in [1:100] do
    let actual := toHex (hmacSha256 key message)
    checkEq s!"HMAC-SHA256, RFC 4231 case {i}" ((actual.take expected.length).toString) expected
  for (password, salt, iterations, expected) in pbkdf2Vectors do
    checkEq s!"PBKDF2-HMAC-SHA256, RFC 7914, {iterations} iterations"
      (toHex (pbkdf2 password.toUTF8 salt.toUTF8 iterations 64)) expected
  for (message, expected) in sha1Vectors, i in [1:100] do
    checkEq s!"SHA-1, RFC 3174 vector {i}" (toHex (Store.sha1 message)) expected
  for (plain, expected) in base64Vectors do
    checkEq s!"base64, RFC 4648 {plain.quote}" (Net.Base64.encode plain.toUTF8) expected
    checkEq s!"and back from {expected.quote}" ((Net.Base64.decode? expected).bind String.fromUTF8?) (some plain)
  check "what is no base64" (["Z", "Zg==Zg==", "Zm 9v"].all (Net.Base64.decode? · |>.isNone))

end Tests.Server

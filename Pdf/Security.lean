import Pdf.Aes
import Pdf.Object
import Pdf.Rc4
import Pdf.Sha512
import Store.Sha256
import Tex.PdfTeX.Md5

/-! Files that are encrypted, but open without a password. That their makers forbid some uses of them changes nothing here. -/

namespace Pdf

open Store (sha256)
open Tex.PdfTex (md5)

inductive Cipher where
  | none
  | rc4
  | aes
deriving BEq

/-- What it takes to read the objects of an encrypted file. -/
structure Security where
  key : ByteArray
  /-- Whether each object has a key of its own, which follows from this one. -/
  hasObjectKeys : Bool
  strings : Cipher
  streams : Cipher
  /-- What the streams that don't want the usual cipher call theirs. -/
  named : List (String × Cipher)

namespace Security

def unknown : String := "the file is encrypted in an unknown way"

/-- What stands in for the characters that a password lacks. -/
def padding : ByteArray := ⟨#[
  0x28, 0xbf, 0x4e, 0x5e, 0x4e, 0x75, 0x8a, 0x41, 0x64, 0x00, 0x4e, 0x56, 0xff, 0xfa, 0x01, 0x08,
  0x2e, 0x2e, 0x00, 0xb6, 0xd0, 0x68, 0x3e, 0x80, 0x2f, 0x0c, 0xa9, 0xfe, 0x64, 0x53, 0x69, 0x7a]⟩

/-- The hash that PDF 2.0 makes of a password, which is empty here, some random bytes, and what the file has of the user's
password if this one is the owner's. -/
def slowHash (salt user : ByteArray) : ByteArray :=
  go (sha256 (salt ++ user)) 0 0 300
where
  go (hash : ByteArray) (last : UInt8) (round : Nat) : (budget : Nat) → ByteArray
    | 0 => hash.extract 0 32
    | budget + 1 =>
      if 64 ≤ round && last.toNat + 32 ≤ round then hash.extract 0 32
      else
        let text := (List.range 6).foldl (init := hash ++ user) fun text _ => text ++ text
        let mixed := Aes.encrypt (hash.extract 0 16) (hash.extract 16 32) text
        let sum := (mixed.extract 0 16).foldl (init := 0) fun sum byte => sum + byte.toNat
        let hash := if sum % 3 == 0 then sha256 mixed else if sum % 3 == 1 then sha384 mixed else sha512 mixed
        go hash (mixed.get! (mixed.size - 1)) (round + 1) budget

/-- The key of a file whose user or owner has no password, given its `Encrypt` dictionary and the first part of its `ID`. -/
def key? (dict : Dict) (id : ByteArray) (version revision : Nat) : Option ByteArray :=
  let bytes (key : String) (size : Nat) : ByteArray := ((dict.get key).toBytes?.getD .empty).extract 0 size
  let user := bytes "U" 48
  if version == 5 then
    [(user, "UE", .empty), (bytes "O" 48, "OE", user)].findSome? fun (known, locked, user) =>
      let hash (start : Nat) : ByteArray :=
        let salt := known.extract start (start + 8)
        if revision == 5 then sha256 (salt ++ user) else slowHash salt user
      if hash 32 == known.extract 0 32 then some (Aes.decrypt (hash 40) (zeros 16) (bytes locked 32)) else none
  else
    let permissions := ((dict.get "P").toInt?.getD 0 % 2 ^ 32).toNat
    let isWhole := revision < 4 || !((dict.get "EncryptMetadata") matches .bool false)
    let seed := padding ++ bytes "O" 32 ++ ⟨(Array.range 4).map fun index => (permissions >>> (8 * index)).toUInt8⟩ ++ id
      ++ (if isWhole then .empty else ⟨.replicate 4 255⟩)
    let key (size : Nat) : ByteArray :=
      (List.range (if revision == 2 then 0 else 50)).foldl (init := (md5 seed).extract 0 size) fun key _ => (md5 key).extract 0 size
    let isRight (key : ByteArray) : Bool :=
      if revision == 2 then rc4 key padding == user.extract 0 32
      else
        let proof := (List.range 20).foldl (init := md5 (padding ++ id)) fun proof round =>
          rc4 ⟨key.data.map (· ^^^ round.toUInt8)⟩ proof
        proof == user.extract 0 16
    let said := (dict.get "Length").toNat?.getD 40 / 8
    ((if version == 1 then [5] else [said, 16]).map key).find? isRight

def ofDict (dict : Dict) (id : ByteArray) : Except String Security := do
  let number (key : String) : Nat := (dict.get key).toNat?.getD 0
  let version := number "V"
  let revision := number "R"
  if (dict.get "Filter").toName? != some "Standard" || version == 0 || version == 3 || version > 5 || revision < 2 || revision > 6 then
    throw unknown
  let named := (dict.get "CF").toDict.entries.toList.filterMap fun (name, filter) =>
    match (filter.toDict.get "CFM").toName?.getD "None" with
    | "None" => some (name, Cipher.none)
    | "V2" => some (name, .rc4)
    | "AESV2" | "AESV3" => some (name, .aes)
    | _ => none
  let cipher (key : String) : Except String Cipher :=
    if version < 4 then return .rc4
    else match (dict.get key).toName?.getD "Identity" with
      | "Identity" => return .none
      | name => (named.lookup name).elim (throw unknown) pure
  let strings ← cipher "StrF"
  let streams ← cipher "StmF"
  let key ← match key? dict id version revision with
    | some key => pure key
    | none => if strings == .none && streams == .none then pure .empty else throw "the file opens only with a password"
  /- Acrobat fills up a key that is too short for its version with zeros. -/
  let size := if version < 4 then key.size else if version == 4 then 16 else 32
  return { key := (key ++ zeros size).extract 0 size, hasObjectKeys := version < 5, strings, streams, named }

/-- The key for what one of the ciphers has made of an object. -/
def objectKey (security : Security) (number generation : Nat) (cipher : Cipher) : ByteArray :=
  if !security.hasObjectKeys then security.key
  else
    let numbers := #[number, number / 256, number / 65536, generation, generation / 256].map (·.toUInt8)
    let salt := if cipher == .aes then "sAlT".toUTF8 else .empty
    (md5 (security.key ++ ⟨numbers⟩ ++ salt)).extract 0 (min 16 (security.key.size + 5))

def decrypt (security : Security) (number generation : Nat) (cipher : Cipher) (data : ByteArray) : ByteArray :=
  match cipher with
  | .none => data
  | .rc4 => rc4 (security.objectKey number generation .rc4) data
  | .aes =>
    let plain := Aes.decrypt (security.objectKey number generation .aes) (data.extract 0 16) (data.extract 16 data.size)
    /- The last byte says how many were added to fill the last block. -/
    plain.extract 0 (plain.size - min 16 (Syntax.byteAt plain (plain.size - 1)).toNat)

/-- The cipher of a stream, and its entries without the filter by which it may choose another than usual. -/
def ofStream (security : Security) (dict : Dict) : Cipher × Dict :=
  let items (key : String) : Array Object := match dict.get key with
    | .array items => items
    | .null => #[]
    | item => #[item]
  let filters := items "Filter"
  if (filters[0]?.bind (·.toName?)) != some "Crypt" then (security.streams, dict)
  else
    let settings := items "DecodeParms"
    let name := ((settings.getD 0 .null).toDict.get "Name").toName?.getD "Identity"
    ((security.named.lookup name).getD .none,
      (dict.insert "Filter" (.array (filters.extract 1))).insert "DecodeParms" (.array (settings.extract 1)))

/-- Decrypts an object that the file has by itself. Those in an object stream are encrypted only along with that. -/
partial def unlock (security : Security) (number generation : Nat) (object : Object) : Object :=
  match object with
  | .string bytes => .string (security.decrypt number generation security.strings bytes)
  | .array items => .array (items.map (security.unlock number generation))
  | .dict dict => .dict (dict.map (security.unlock number generation))
  | .stream dict data =>
    let (cipher, dict) := security.ofStream dict
    .stream (dict.map (security.unlock number generation)) (security.decrypt number generation cipher data)
  | object => object

end Security

end Pdf

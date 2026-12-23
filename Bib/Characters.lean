/-!
# Characters (§21–§35, §62, §63)

BibTeX reads, compares, and writes bytes. As in TeX Live's version, those from 128 on count as letters.

The section numbers in `Bib` are those of `bibtex.web`, version 0.99e.
-/

namespace Bib

scoped instance : Coe Char UInt8 := ⟨Char.toUInt8⟩
scoped instance : Coe String ByteArray := ⟨String.toUTF8⟩

/-- §31. What a character is to the scanner. -/
inductive LexClass where
  | illegal
  | whiteSpace
  | alpha
  | numeric
  /-- Joins the parts of a name, much as white space separates them. -/
  | sepChar
  | other
deriving BEq

/-- §32 -/
def lexClass (c : UInt8) : LexClass :=
  if c == ' ' || c == '\t' || c == '\r' then .whiteSpace
  else if c < ' ' || c == 127 then .illegal
  else if c == '~' || c == '-' then .sepChar
  else if c >= '0' && c <= '9' then .numeric
  else if c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= 128 then .alpha
  else .other

def isWhite (c : UInt8) : Bool := lexClass c == .whiteSpace
def isAlpha (c : UInt8) : Bool := lexClass c == .alpha
def isNumeric (c : UInt8) : Bool := lexClass c == .numeric
def isSepChar (c : UInt8) : Bool := lexClass c == .sepChar

/-- §33. Whether a character can be part of an identifier. -/
def isIdChar (c : UInt8) : Bool :=
  c > ' ' && !(c == '"' || c == '#' || c == '%' || c == '\'' || c == '(' || c == ')' || c == ',' || c == '='
    || c == '{' || c == '}')

/-- §35. The widths of the characters from the space to the tilde in `cmr10`, in hundredths of a point. -/
private def widths : Array Nat := #[
  278, 278, 500, 833, 500, 833, 778, 278, 389, 389, 500, 778, 278, 333, 278, 500,
  500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 278, 278, 278, 778, 472, 472,
  778, 750, 708, 722, 764, 681, 653, 785, 750, 361, 514, 778, 625, 917, 750, 778,
  681, 778, 736, 556, 722, 750, 750, 1028, 750, 750, 611, 278, 500, 278, 500, 278,
  278, 500, 556, 444, 556, 444, 306, 500, 556, 278, 306, 528, 278, 833, 556, 500,
  556, 528, 392, 394, 389, 556, 528, 722, 528, 528, 444, 500, 1000, 500, 500]

/-- §35. How wide a character is. Only the space and printing characters of ASCII have a width. -/
def charWidth (c : UInt8) : Nat :=
  if c < ' ' then 0 else widths.getD (c.toNat - 32) 0

def toLower (c : UInt8) : UInt8 := if c >= 'A' && c <= 'Z' then c + 32 else c
def toUpper (c : UInt8) : UInt8 := if c >= 'a' && c <= 'z' then c - 32 else c

/-- §62 -/
def lowerCase (s : ByteArray) : ByteArray :=
  s.foldl (fun result c => result.push (toLower c)) (.emptyWithCapacity s.size)

/-- §63 -/
def upperCase (s : ByteArray) : ByteArray :=
  s.foldl (fun result c => result.push (toUpper c)) (.emptyWithCapacity s.size)

/-- The first position from `k` on, but not after `stop`, whose byte does not satisfy `p`, or else `stop`. -/
@[specialize] def skipWhile (s : ByteArray) (p : UInt8 → Bool) (stop k : Nat) : Nat :=
  if h : k < stop then
    if p (s.get! k) then skipWhile s p stop (k + 1) else k
  else k
termination_by stop - k

end Bib

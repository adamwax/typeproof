import Font.OpenType.Bidi
import Pdf.Encoding

/-! The letters that the glyphs of a PDF show, and the order in which they stand there. Those of Hebrew and Arabic are read from right
to left. -/

namespace Pdf.Spelling

open Font.OpenType (Bidi.classOf Bidi.levels Bidi.order mirror?)

/-- Whether a letter is read from right to left, or a sign that belongs to such a letter. Numbers are not. -/
def isFromRight (letter : Char) : Bool :=
  0x590 ≤ letter.toNat && match Bidi.classOf letter.val with
    | .r | .al => true
    | .nsm => letter.toNat < 0x900
    | _ => false

/-- Whether a text starts with a letter that is read from right to left. -/
def isRightToLeft (text : String) : Bool := text.front?.any isFromRight

/-- The letters of a text in the order in which they stand on a line, from left to right. Brackets are as they look there. -/
def fromLeft (text : String) : String :=
  let letters := text.toList
  if !letters.any isFromRight then text
  else if letters.all isFromRight then .ofList letters.reverse
  else
    let letters := (letters.map (·.val)).toArray
    .ofList <| (Bidi.order (Bidi.levels letters)).toList.flatMap fun { start, stop, isRightToLeft } =>
      let part := (letters.extract start stop).toList
      (if isRightToLeft then part.reverse.map fun letter => (mirror? letter).getD letter else part).map fun letter => .ofNat letter.toNat

/-- The first character of each run that shows the same letters, and these. -/
private def presentation : Thunk (Array UInt32 × Array (Array UInt32)) := .mk fun _ =>
  let rows := (((include_str "presentation.txt").splitOn "\n").map Font.OpenType.Characters.numbers).toArray.filter (!·.isEmpty)
  (rows.map (·[0]!), rows.map (·.drop 1))

/-- The letters that one sees in a character that Unicode has only for older encodings, such as a ligature or an Arabic letter in one of
its forms. There are none for other characters. -/
def presented (char : UInt32) : Array UInt32 :=
  if char < 0xFB00 || 0xFF00 ≤ char then #[]
  else
    let (starts, letters) := presentation.get
    letters[Font.OpenType.lastUpTo starts char]!

/-- The letters that a glyph with a text shows, from left to right. The variation selectors that TeX's list of glyphs gives to large
brackets are none, nor are spaces without a width. -/
def ofGlyph (text : String) : String :=
  if text.toList.all (·.toNat < 0x590) then text
  else fromLeft <| text.foldl (init := "") fun text letter =>
    let code := letter.toNat
    if code == 0x200b || 0xfe00 ≤ code && code ≤ 0xfe0d then text
    else match (presented letter.val).toList with
      | [] => text.push letter
      | letters => text ++ .ofList (letters.map fun letter => .ofNat letter.toNat)

/-- Whether it only stands above or below a letter, as the points of Hebrew and the vowels of Arabic do. The accents of Latin letters do
not count, which TeX sets before them. -/
def isSign (letter : Char) : Bool := 0x590 ≤ letter.toNat && letter.toNat < 0x1ab0 && Bidi.classOf letter.val == .nsm

/-- The text that a name stands for in the Hebrew and Arabic fonts of TeX's packages `cjhebrew` and `arabi`. These have Adobe's names with
some parts added or in another place, such as in `memfinal` and `alefwithhamzaaboveisolated`, or several of them in one, such as in
`kaffinalqamats`. -/
def named? (name : String) : Option String :=
  let replace (changes : List (String × String)) : String := changes.foldl (fun name (old, new) => name.replace old new) name
  let arabic := replace <| ["with", "arabic", "isolated", "indicdigit", "mark", "sign"].map (·, "")
  let arabic? := [s!"{arabic}arabic", s!"{arabic}isolatedarabic", s!"{arabic.dropEndWhile 'h'}arabic"].findSome? (GlyphNames.list.get[·]?)
  let hebrew := replace [("qibuts", "qubuts"), ("mapiq", "dagesh"), ("furtivum", "")]
  arabic?.or (if hebrew.length > 40 then none else (split hebrew hebrew.length).filter (!·.isEmpty))
where
  hebrew? (name : String) : Option String :=
    let names := [name, s!"{name}hebrew"] ++ if name.endsWith "final" then [s!"final{name.dropEnd 5}"] else []
    (names.findSome? (GlyphNames.list.get[·]?)).filter (·.toList.all isFromRight)
  /-- Takes the longest name from the start as long as there are any. Digits at the end only count the forms of a sign. -/
  split (name : String) : (budget : Nat) → Option String
    | 0 => if name.isEmpty then some "" else none
    | budget + 1 =>
      if name.all (·.isDigit) then some ""
      else (List.range name.length).reverse.findSome? fun last => do
        return (← hebrew? (name.take (last + 1)).copy) ++ (← split (name.drop (last + 1)).copy budget)

end Pdf.Spelling

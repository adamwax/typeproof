import Pdf.Spelling
import Web.Unicode

/-! Letters with accents, and characters that look alike. Which letters have accents comes from Unicode, whose notice
`COPYING` leads to. -/

namespace Web.Letters

/-- The letters from U+00C0 to U+024F without their accents. -/
def latin : Array Char := "AAAAAAÆCEEEEIIIIÐNOOOOO×OUUUUYÞßaaaaaaæceeeeiiiiðnooooo÷ouuuuyþy\
AaAaAaCcCcCcCcDdDdEeEeEeEeEeGgGgGgGgHhHhIiIiIiIiIiĲĳJjKkĸLlLlLlĿŀLlNnNnNnŉŊŋOoOoOoŒœRrRrRrSsSsSsSsTtTtTtUuUuUuUuUuUuWwYyYZzZzZzſ\
ƀƁƂƃƄƅƆƇƈƉƊƋƌƍƎƏƐƑƒƓƔƕƖƗƘƙƚƛƜƝƞƟOoƢƣƤƥƦƧƨƩƪƫƬƭƮUuƱƲƳƴƵƶƷƸƹƺƻƼƽƾƿǀǁǂǃǄǅǆǇǈǉǊǋǌ\
AaIiOoUuUuUuUuUuǝAaAaÆæǤǥGgKkOoOoƷʒjǱǲǳGgǶǷNnAaÆæOoAaAaEeEeIiIiOoOoRrRrUuUuSsTtȜȝHhȠȡȢȣȤȥAaEeOoOoOoOoYy\
ȴȵȶȷȸȹȺȻȼȽȾȿɀɁɂɃɄɅɆɇɈɉɊɋɌɍɎɏ".toList.toArray

/-- The letters from U+1E00 to U+1EFF without their accents. -/
def moreLatin : Array Char := "AaBbBbBbCcDdDdDdDdDdEeEeEeEeEeFfGgHhHhHhHhHhIiIiKkKkKkLlLlLlLlMmMmMmNnNnNnNnOoOoOoOoPpPp\
RrRrRrRrSsSsSsSsSsTtTtTtTtUuUuUuUuUuVvVvWwWwWwWwWwXxXxYyZzZzZzhtwyẚſẜẝẞẟ\
AaAaAaAaAaAaAaAaAaAaAaAaEeEeEeEeEeEeEeEeIiIiOoOoOoOoOoOoOoOoOoOoOoOoUuUuUuUuUuUuUuYyYyYyYyỺỻỼỽỾỿ".toList.toArray

/-- A letter without its accent, or one character for all quotes, dashes, spaces or digits that count as the same. Arabic letters are
written in several ways, too. -/
def plain (c : Char) : Char :=
  let code := c.toNat
  if code < 0x80 then if c.isWhitespace then ' ' else c
  else if 0xc0 ≤ code && code < 0x250 then latin.getD (code - 0xc0) c
  else if 0x1e00 ≤ code && code < 0x1f00 then moreLatin.getD (code - 0x1e00) c
  else match c with
    | '‘' | '’' | '‚' | '‛' | '′' => '\''
    | '“' | '”' | '„' | '‟' | '″' => '"'
    | '‐' | '‑' | '‒' | '–' | '—' | '−' => '-'
    | 'ϵ' => 'ε'
    | 'ϑ' => 'θ'
    | 'ϖ' => 'π'
    | 'ϱ' => 'ρ'
    | 'ς' => 'σ'
    | 'ϕ' => 'φ'
    | 'آ' | 'أ' | 'إ' | 'ٱ' => 'ا'
    | 'ؤ' => 'و'
    | 'ئ' | 'ى' | 'ی' => 'ي'
    | 'ة' | 'ۀ' => 'ه'
    | 'ک' => 'ك'
    | '׳' => '\''
    | '״' => '"'
    | '־' => '-'
    | _ => if 0x660 ≤ code && code < 0x66a || 0x6f0 ≤ code && code < 0x6fa then .ofNat ('0'.toNat + code % 16)
      else if code == 0xa0 || (0x2000 ≤ code && code ≤ 0x200a) || code == 0x202f || code == 0x3000 then ' ' else c

/-- The letters that a character is written with where no others are at hand: without accents, with two of them for `ß` or `æ`,
and none for an accent by itself or the stroke that makes an Arabic word longer. -/
def spelled (c : Char) : List Char :=
  if c.toNat < 0x80 then [plain c]
  else match c with
    | 'ß' => ['s', 's']
    | 'ẞ' => ['S', 'S']
    | 'æ' => ['a', 'e']
    | 'Æ' => ['A', 'E']
    | 'œ' => ['o', 'e']
    | 'Œ' => ['O', 'E']
    | '\u200B' | 'ـ' => []
    | c => if Unicode.attaches c then [] else [plain c]

/-- Makes a capital without an accent small, in the Latin, Greek and Cyrillic scripts. -/
def small (c : Char) : Char :=
  let code := c.toNat
  let isWithin (first last : Nat) : Bool := first ≤ code && code ≤ last
  if code < 0x80 then c.toLower
  else if (isWithin 0xc0 0xde && c != '×') || isWithin 0x391 0x3a9 || isWithin 0x410 0x42f then .ofNat (code + 0x20)
  else if isWithin 0x400 0x40f then .ofNat (code + 0x50)
  else if isWithin 0x100 0x17f && code % 2 == 0 then .ofNat (code + 1)
  else c

/-- A text in small letters without accents, to look for something in. -/
def folded (text : String) : String :=
  .ofList ((text.toList.flatMap spelled).map small)

/-- For each accent, some letters, each followed by the same letter with that accent. -/
def accented : List (Char × String) := [
  ('`', "AÀEÈIÌOÒUÙaàeèiìoòuùNǸnǹWẀwẁYỲyỳ"),
  ('´', "AÁEÉIÍOÓUÚYÝaáeéiíoóuúyýCĆcćLĹlĺNŃnńRŔrŕSŚsśZŹzźGǴgǵÆǼæǽØǾøǿKḰkḱMḾmḿPṔpṕWẂwẃ"),
  ('ˆ', "AÂEÊIÎOÔUÛaâeêiîoôuûCĈcĉGĜgĝHĤhĥJĴjĵSŜsŝWŴwŵYŶyŷZẐzẑ"),
  ('˜', "AÃNÑOÕaãnñoõIĨiĩUŨuũVṼvṽEẼeẽYỸyỹ"),
  ('¨', "AÄEËIÏOÖUÜaäeëiïoöuüyÿYŸHḦhḧWẄwẅXẌxẍtẗ"),
  ('˚', "AÅaåUŮuůwẘyẙ"),
  ('¸', "CÇcçGĢgģKĶkķLĻlļNŅnņRŖrŗSŞsşTŢtţEȨeȩDḐdḑHḨhḩ"),
  ('¯', "AĀaāEĒeēIĪiīOŌoōUŪuūÆǢæǣYȲyȳGḠgḡ"),
  ('˘', "AĂaăEĔeĕGĞgğIĬiĭOŎoŏUŬuŭ"),
  ('˛', "AĄaąEĘeęIĮiįUŲuųOǪoǫ"),
  ('˙', "CĊcċEĖeėGĠgġIİZŻzżAȦaȧOȮoȯBḂbḃDḊdḋFḞfḟHḢhḣMṀmṁNṄnṅPṖpṗRṘrṙSṠsṡTṪtṫWẆwẇXẊxẋYẎyẏ"),
  ('ˇ', "CČcčDĎdďEĚeěLĽlľNŇnňRŘrřSŠsšTŤtťZŽzžAǍaǎIǏiǐOǑoǒUǓuǔGǦgǧKǨkǩjǰHȞhȟ"),
  ('˝', "OŐoőUŰuű")]

/-- The accents, each followed by the character that puts it on the letter before. -/
def attached : String := "`\u0300´\u0301ˆ\u0302˜\u0303¯\u0304˘\u0306˙\u0307¨\u0308˚\u030A˝\u030Bˇ\u030C¸\u0327˛\u0328"

/-- What follows a character in a list of pairs. -/
def partner? (pairs : String) (c : Char) : Option Char :=
  let rec go : List Char → Option Char
    | first :: second :: rest => if first == c then some second else go rest
    | _ => none
  go pairs.toList

/-- Whether a character keeps the letters before and after it from joining, or makes them do so. Some languages need that. -/
def isJoiner (c : Char) : Bool := c == '\u200C' || c == '\u200D'

/-- Whether TeX sets a character over the letter that comes next. -/
def isMark (c : Char) : Bool :=
  c == '`' || (c.toNat ≥ 0xa8 && !Pdf.Spelling.isSign c && !isJoiner c && (Unicode.attaches c || (partner? attached c).isSome))

/-- A letter with an accent, if there is a character for that. -/
def withAccent? (accent letter : Char) : Option Char := do
  let letter := match letter with
    | 'ı' => 'i'
    | 'ȷ' => 'j'
    | letter => letter
  partner? (← accented.lookup accent) letter

/-- Signs, each followed by the same sign with a stroke through it. -/
def struck : String := "=≠∈∉∋∌≡≢∼≁≈≉≃≄≅≇<≮>≯≤≰≥≱⊂⊄⊃⊅⊆⊈⊇⊉∃∄∣∤∥∦⊢⊬⊨⊭≺⊀≻⊁→↛←↚↔↮⇒⇏⇔⇎"

/-- What a mark that TeX sets over a letter or a sign makes of it. -/
def compose? (mark letter : Char) : Option String :=
  if !isMark mark || letter.isWhitespace then none
  else match if mark == '\u0338' then partner? struck letter else withAccent? mark letter with
    | some whole => some (.singleton whole)
    | none => some (.ofList [letter, (partner? attached mark).getD mark])

end Web.Letters

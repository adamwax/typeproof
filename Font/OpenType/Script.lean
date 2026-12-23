import Font.OpenType.Characters

/-! The names that OpenType has for scripts and languages. -/

namespace Font.OpenType

private def tags (names : String) : Array Tag := (Pdf.words names).map tag

namespace Script

/-- The scripts whose newer fonts go by names of their own, which end in a digit. -/
private def renamed : Array (Tag × Tag) :=
  #[("Beng", "bng2"), ("Deva", "dev2"), ("Gujr", "gjr2"), ("Guru", "gur2"), ("Knda", "knd2"), ("Mlym", "mlm2"),
    ("Orya", "ory2"), ("Taml", "tml2"), ("Telu", "tel2"), ("Mymr", "mym2")].map fun (script, name) => (tag script, tag name)

/-- The script that a font's name for it stands for, by its name in ISO 15924. It's 0 for `DFLT`, which stands for all
scripts. -/
def ofTag (name : Tag) : Tag :=
  let digit := name.toUInt8
  if digit == 0x32 || digit == 0x33 then
    ((renamed.find? (·.2 == name &&& 0xFFFFFF00 ||| 0x32)).map (·.1)).getD (tag "Zzzz")
  else if name == tag "DFLT" then 0
  else if name == tag "math" then tag "Zmth"
  else
    -- Names of fewer than four letters repeat the last one.
    let name := if name &&& 0xFF00 == 0x2000 then name ||| (name >>> 8 &&& 0xFF00) else name
    let name := if name &&& 0xFF == 0x20 then name ||| (name >>> 8 &&& 0xFF) else name
    name &&& ~~~0x20000000

/-- The names that a font may have for a script, the best ones first. -/
def tags (script : Tag) : Array Tag :=
  let new := match renamed.find? (·.1 == script) with
    | some (_, name) => if name == tag "mym2" then #[name] else #[name ||| 1, name]
    | none => #[]
  if script == 0 then #[]
  else new.push <|
    match #[("Zmth", "math"), ("Hira", "kana"), ("Laoo", "lao"), ("Yiii", "yi"), ("Nkoo", "nko"), ("Vaii", "vai")].find?
        fun (name, _) => script == tag name with
    | some (_, name) => tag name
    | none => script ||| 0x20000000

/-- Whether a script is written from right to left. It's `none` for scripts that are written in both directions. -/
def isRightToLeft? (script : Tag) : Option Bool :=
  if rightToLeft.contains script then some true
  else if both.contains script then none
  else some false
where
  rightToLeft : Array Tag := OpenType.tags
    "Arab Hebr Syrc Thaa Cprt Khar Phnx Nkoo Lydi Avst Armi Phli Prti Sarb Orkh Samr Mand Merc Mero Mani Mend Nbat Narb
    Palm Phlp Hatr Adlm Rohg Sogo Sogd Elym Chrs Yezi Ougr Gara Sidt"
  both : Array Tag := OpenType.tags "Hung Ital Runr Tfng"

/-- The script of a text, which is that of the first character that isn't used in several scripts. -/
def ofText (text : Array UInt32) : Tag :=
  (text.findSome? fun char =>
    let { script, .. } := traits char
    if [tag "Zyyy", tag "Zinh", tag "Zzzz"].contains script then none else some script).getD 0

end Script

/-- The names of some languages, each followed by all names that a font may have for it. -/
private def groups : Thunk (Array (Array Tag)) := .mk fun _ =>
  ((include_str "characters/languages.txt").split '\n').toArray.map (tags ·.toString)

/-- The names that a font may have for a language, the best ones first. Besides the given name, these are the names of
larger groups that the language belongs to. -/
def languageTags (name : Tag) : Array Tag :=
  if name == tag "dflt" then #[]
  else (groups.get.find? (·[0]? == some name)).elim #[name] fun names => names.extract 1 names.size

end Font.OpenType

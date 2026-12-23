import Biber.Unicode

/-!
# Macros for characters

Biber writes out macros such as `\"o` and `\ss` as characters, so that names and titles can be compared and sorted. If the encoding
of the reference list lacks a character, it makes macros of them again. The tables below have the macros that its documentation
lists in `utf8-macro-map.html` (see `COPYING`). How it treats braces, white space, and accents on something that is not a letter was
found out by trying it.
-/

namespace Biber.Decode

/-- Names of macros, each with the character that it stands for. -/
private def table (text : String) : List (String × Char) :=
  pairs (text.splitOn " ")
where
  pairs : List String → List (String × Char)
    | name :: value :: rest => (name, value.front) :: pairs rest
    | _ => []

/-- Macros that are part of a word. They are only replaced where the word cannot go on with their names. Of several for a character,
the last one is what the character becomes. -/
private def letterTable : Thunk (List (String × Char)) := Thunk.mk fun _ => table
  "AA Å AE Æ DH Ð O Ø Thorn Þ TH Þ ss ß aa å ae æ dh ð o ø textthorn þ textthornvari þ textthornvarii þ \
   textthornvariii þ textthornvariv þ th þ DJ Đ textcrd đ dj đ textHbar Ħ textcrh ħ texthbar ħ i ı j ȷ IJ Ĳ ij ĳ \
   textkra ĸ L Ł textbarl ł l ł NG Ŋ ng ŋ OE Œ oe œ textTbar Ŧ textTstroke Ŧ texttbar ŧ texttstroke ŧ textcrb ƀ \
   textBhook Ɓ textOopen Ɔ textChook Ƈ textchook ƈ texthtc ƈ textDafrican Ɖ textDhook Ɗ textEreversed Ǝ textEopen Ɛ \
   textFhook Ƒ textflorin ƒ textGammaafrican Ɣ texthvlig ƕ hv ƕ textIotaafrican Ɩ textKhook Ƙ textkhook ƙ texthtk ƙ \
   textcrlambda ƛ textNhookleft Ɲ OHORN Ơ ohorn ơ textPhook Ƥ textphook ƥ texthtp ƥ textEsh Ʃ ESH Ʃ textlooptoprevesh ƪ \
   textpalhookbelow ƫ textThook Ƭ textthook ƭ texthtt ƭ textTretroflexhook Ʈ UHORN Ư uhorn ư textVhook Ʋ textYhook Ƴ \
   textyhook ƴ textEzh Ʒ texteturned ǝ textturna ɐ textscripta ɑ textturnscripta ɒ textbhook ɓ texthtb ɓ textoopen ɔ \
   textopeno ɔ textctc ɕ textdtail ɖ textrtaild ɖ textdhook ɗ texthtd ɗ textreve ɘ textschwa ə textrhookschwa ɚ \
   texteopen ɛ textepsilon ɛ textrevepsilon ɜ textrhookrevepsilon ɝ textcloserevepsilon ɞ textbardotlessj ɟ texthtg ɠ \
   textscriptg ɡ textscg ɢ textgammalatinsmall ɣ textgamma γ textramshorns ɤ textturnh ɥ texthth ɦ texththeng ɧ \
   textbari ɨ textiotalatin ɩ textiota ι textsci ɪ textltilde ɫ textbeltl ɬ textrtaill ɭ textlyoghlig ɮ textturnm ɯ \
   textturnmrleg ɰ textltailm ɱ textltailn ɲ textnhookleft ɲ textrtailn ɳ textscn ɴ textbaro ɵ textscoelig ɶ \
   textcloseomega ɷ textphi ɸ textturnr ɹ textturnlonglegr ɺ textturnrrtail ɻ textlonglegr ɼ textrtailr ɽ \
   textfishhookr ɾ textlhti ɿ textscr ʀ textinvscr ʁ textrtails ʂ textesh ʃ texthtbardotlessj ʄ textraisevibyi ʅ \
   textctesh ʆ textturnt ʇ textrtailt ʈ texttretroflexhook ʈ textbaru ʉ textupsilon υ textscriptv ʋ textvhook ʋ \
   textturnv ʌ textturnw ʍ textturny ʎ textscy ʏ textrtailz ʐ textctz ʑ textezh ʒ textyogh ʒ textctyogh ʓ \
   textglotstop ʔ textrevglotstop ʕ textinvglotstop ʖ textstretchc ʗ textbullseye ʘ textscb ʙ textcloseepsilon ʚ \
   texthtscg ʛ textsch ʜ textctj ʝ textturnk ʞ textscl ʟ texthtq ʠ textbarglotstop ʡ textbarrevglotstop ʢ textdzlig ʣ \
   textdyoghlig ʤ textdctzlig ʥ texttslig ʦ textteshlig ʧ texttesh ʧ texttctclig ʨ hamza ʾ ain ʿ ayn ʿ textprimstress ˈ \
   textlengthmark ː"

private def symbolTable : Thunk (List (String × Char)) := Thunk.mk fun _ => table
  "textendash – textemdash — textquoteleft ‘ textquoteright ’ quotesinglbase ‚ textquotedblleft “ textquotedblright ” \
   quotedblbase „ dag † ddag ‡ textbullet • textperthousand ‰ textpertenthousand ‱ guilsinglleft ‹ guilsinglright › \
   textreferencemark ※ textinterrobang ‽ textoverline ‾ langle ⟨ rangle ⟩ textquotedbl \" textquotesingle ' \
   textasteriskcentered * textless < textequals = textgreater > textbar | textexclamdown ¡ textcent ¢ textsterling £ \
   pounds £ textcurrency ¤ textyen ¥ textbrokenbar ¦ textsection § S § textasciidieresis ¨ textcopyright © copyright © \
   textordfeminine ª guillemotleft « textminus − textregistered ® textasciimacron ¯ textdegree ° texttwosuperior ² \
   textthreesuperior ³ textasciiacute ´ textparagraph ¶ P ¶ textcentereddot · textperiodcentered · textasciicedilla ¸ \
   textonesuperior ¹ textordmasculine º guillemotright » textonequarter ¼ textonehalf ½ textthreequarters ¾ \
   textquestiondown ¿"

private def letters : Thunk (Std.HashMap String Char) := Thunk.mk fun _ => .ofList letterTable.get

private def symbols : Thunk (Std.HashMap String Char) := Thunk.mk fun _ =>
  .ofList (("nobreakspace", '\u00A0') :: symbolTable.get)

/-- Accents whose names are letters, each with the number of the combining character. -/
private def accentTable : Thunk (List (String × Char)) := Thunk.mk fun _ => pairs <| String.splitOn (sep := " ")
  "textvbaraccent 30D textdoublevbaraccent 30E textdotbreve 310 textturncommaabove 312 textcommaabove 313 textrevcommaabove 314 \
   textcommaabover 315 textlangleabove 31A textovercross 33D overbridge 346 crtilde 34A textoverw 34A dottedtilde 34B \
   doubletilde 34C textrightarrowhead 350 textlefthalfring 351 textrighthalfring 357 textdoublebreve 35D \
   textdoublemacron 35E textdoublemacronbelow 35F textdoubletilde 360 texttoptiebar 361 sliding 362 textsubgrave 316 \
   textsubacute 317 textadvancing 318 textretracting 319 textrighthorn 31B textsublhalfring 31C textraising 31D \
   textlowering 31E textsubplus 31F textsubbar 320 textsubminus 320 textpalhookbelow 321 textsubumlaut 324 \
   textsubring 325 textcommabelow 326 textsyllabic 329 textsubbridge 32A textsubw 32B textsubwedge 32C \
   textsubcircnum 32D textsubbreve 32E textundertie 32E textsubarch 32F textsubtilde 330 subdoublebar 347 \
   textsuperimposetilde 334 textlstrokethru 336 textsstrikethru 337 textlstrikethru 338 textsubrhalfring 339 \
   textinvsubbridge 33A textsubsquare 33B textseagull 33C subdoublevert 348 subcorner 349 spreadlips 34D whistle 34E \
   sublptr 354 subrptr 355 textrightuparrowhead 356 \
   u 306 h 309 r 30A H 30B v 30C U 30E G 30F M 322 d 323 c 327 k 328 b 331 B 335 t 311"
where
  pairs : List String → List (String × Char)
    | name :: digits :: rest => (name, hexadecimal digits) :: pairs rest
    | _ => []
  hexadecimal (digits : String) : Char :=
    .ofNat (digits.foldl (init := 0) fun n c => 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 55)

private def namedAccents : Thunk (Std.HashMap String Char) := Thunk.mk fun _ => .ofList accentTable.get

private def signs : List (Char × Char) :=
  [('`', '\u0300'), ('\'', '\u0301'), ('^', '\u0302'), ('~', '\u0303'), ('=', '\u0304'), ('.', '\u0307'), ('"', '\u0308')]

/-! ## Reading -/

private def isAsciiLetter (c : Char) : Bool := c.isAlpha

/-- What can be in a word: letters, marks, digits, and characters such as `_`. -/
private def wordCharacters : Thunk CharSet := Thunk.mk fun _ =>
  ["L", "M", "N", "Pc"].foldl (init := {}) fun set name => set.union ((Unicode.property? name).getD {})

private def isMark (c : Char) : Bool :=
  c.val >= 0x300 && Unicode.marks.get.contains c

/-- Where the characters that fulfil a condition end. -/
private partial def skipWhile (text : Array Char) (condition : Char → Bool) (k : Nat) : Nat :=
  if h : k < text.size then if condition text[k] then skipWhile text condition (k + 1) else k else k

private def skipSpace (text : Array Char) (k : Nat) : Nat :=
  skipWhile text Unicode.isSpace k

/-- The end of a letter with its marks. -/
private def letterEnd? (text : Array Char) (k : Nat) : Option Nat := do
  let c ← text[k]?
  guard (Unicode.isLetter c)
  return skipWhile text isMark (k + 1)

/-- The end of a braced group with one letter in it. -/
private def groupEnd? (text : Array Char) (k : Nat) : Option Nat := do
  guard (text[k]? == some '{')
  let stop ← letterEnd? text (k + 1)
  guard (text[stop]? == some '}')
  return stop + 1

private def slice (text : Array Char) (start stop : Nat) : Array Char :=
  text.extract start stop

private def nameAt (text : Array Char) (start : Nat) : String × Nat :=
  let stop := skipWhile text isAsciiLetter start
  (.ofList (slice text start stop).toList, stop)

/-! ## Macros without an argument -/

/-- Passes over what ends the name of a macro: an empty group or white space. -/
private def skipEndOfName (text : Array Char) (k : Nat) : Nat :=
  if text[k]? == some '{' && text[k + 1]? == some '}' then k + 2 else skipSpace text k

/-- The character of `\char"41`, `\char'101`, or `\char65`, and where its number ends. -/
private def characterByNumber? (text : Array Char) (k : Nat) : Option (Char × Nat) := do
  let (base, start) := match text[k]? with
    | some '"' => (16, k + 1)
    | some '\'' => (8, k + 1)
    | _ => (10, k)
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else if isAsciiLetter c then c.toLower.toNat - 87 else 36
  let stop := skipWhile text (digit · < base) start
  guard (stop >= start + 2)
  let number := (slice text start stop).foldl (init := 0) fun n c => base * n + digit c
  guard (number.isValidChar && number > 0)
  return (.ofNat number, stop)

/-- Replaces the macros that stand for a character alone. A space with a backslash after a macro only ends the macro. -/
private partial def replaceMacros (text : Array Char) : Array Char :=
  go 0 (.mkEmpty text.size)
where
  go (k : Nat) (result : Array Char) : Array Char :=
    match text[k]? with
    | none => result
    | some '\\' =>
      let (name, stop) := nameAt text (k + 1)
      if name.isEmpty then
        let dashes := skipWhile text (· == '-') (k + 1) - (k + 1)
        if dashes >= 3 then go (skipEndOfName text (k + 4)) (result.push '—')
        else if dashes == 2 then go (skipEndOfName text (k + 3)) (result.push '–')
        else go (k + 1) (result.push '\\')
      else
        let isEndedBySpace := text[stop]? == some '\\' && (text[stop + 1]?.any Unicode.isSpace)
        let next? := if isEndedBySpace then none else text[stop]?
        let isWordOver := !next?.any wordCharacters.get.contains
        let character? := if isWordOver then letters.get[name]? <|> symbols.get[name]? else symbols.get[name]?
        match character? with
        | some c => go (if isEndedBySpace then stop + 1 else skipEndOfName text stop) (result.push c)
        | none =>
          match if name == "char" then characterByNumber? text stop else none with
          | some (c, stop) => go stop (result.push c)
          | none =>
            let result := result ++ slice text k stop
            if isEndedBySpace then go (stop + 1) (result ++ #['{', '}']) else go stop result
    | some c => go (k + 1) (result.push c)

/-! ## Accents -/

/-- An accent and what it is on. -/
private inductive Accented
  /-- One character with its marks, up to a place in the text. -/
  | one (text : Array Char) (stop : Nat)
  /-- Anything else that replaces the text up to a place. -/
  | other (text : Array Char) (stop : Nat)

/-- What becomes of an accent whose macro goes from `start` to `stop`. -/
private def accented? (text : Array Char) (start stop : Nat) (mark : Char) (isSign : Bool) (before? : Option Char) :
    Option Accented :=
  let argument := skipSpace text stop
  let withMark (first last next : Nat) : Accented :=
    /- An acute accent on a dotless i is the usual letter. The other accents stay on the dotless one. -/
    let letter := if mark == '\u0301' && text[first]? == some 'ı' then #['i'] ++ slice text (first + 1) last else slice text first last
    .one (letter.push mark) next
  if let some last := letterEnd? text argument then some (withMark argument last last)
  else if let some last := groupEnd? text argument then some (withMark (argument + 1) (last - 1) last)
  else if text[argument]? == some '{' then
    if let some last := pairEnd? argument then
      let middle := (letterEnd? text (argument + 1)).getD last
      some (.other (slice text (argument + 1) middle ++ #['\u0361'] ++ slice text middle (last - 1)) last)
    else if isSign || argument > stop then
      /- The accent stays, but without braces around a single character. -/
      let last := skipWhile text isMark (argument + 2)
      let isSingle := text[last]? == some '}' && text[argument + 1]? != some '}' && text[argument + 1]? != some '{'
      if isSingle then some (.other (slice text start argument ++ slice text (argument + 1) last) (last + 1)) else none
    else if text[argument + 1]? == some '}' then some (.other #[mark] (argument + 2))
    else some (.other #['{', mark] (argument + 1))
  else if isSign || argument > stop then none
  else match text[argument]? with
    | none => none
    | some c =>
      let isShort := stop == start + 2
      if isShort && ".,;:%".contains c && before?.any (· != '{') then some (.other #[mark] argument) else
      let last := skipWhile text isMark (argument + 1)
      some (.one ((slice text argument last).push mark) last)
where
  /-- The end of a braced group with the two letters that a tie connects. -/
  pairEnd? (group : Nat) : Option Nat := do
    guard (mark == '\u0311' && stop == start + 2)
    let last ← letterEnd? text (← letterEnd? text (group + 1))
    guard (text[last]? == some '}')
    return last + 1

/-- Whether a text ends in a macro with a brace after it, which starts the argument of the macro. -/
private partial def endsInArgument (text : Array Char) : Bool :=
  go (text.size - 1)
where
  go (k : Nat) : Bool :=
    match k with
    | 0 => false
    | k + 1 => if isAsciiLetter text[k]! then go k else text[k]! == '\\' && k + 2 < text.size

/-- Puts accents on characters, from left to right. The braces around a character with an accent go away, unless they are
those of an argument. -/
private partial def replaceAccents (text : Array Char) : Array Char :=
  go 0 (.mkEmpty text.size)
where
  go (k : Nat) (result : Array Char) : Array Char :=
    match text[k]? with
    | none => result
    | some '\\' =>
      let sign? := text[k + 1]?.bind (signs.lookup ·)
      let (name, nameEnd) := nameAt text (k + 1)
      let stop := if sign?.isSome then k + 2 else nameEnd
      match (sign? <|> namedAccents.get[name]?).bind (accented? text k stop · sign?.isSome result.back?) with
      | none =>
        let stop := max stop (min (k + 1) text.size)
        go stop (result ++ slice text k stop)
      | some (.other replacement stop) => go stop (result ++ replacement)
      | some (.one character stop) =>
        if result.back? == some '{' && text[stop]? == some '}' && !endsInArgument result then
          go (stop + 1) (result.pop ++ character)
        else go stop (result ++ character)
    | some c => go (k + 1) (result.push c)

/-! ## Writing -/

/-- The macro for each character. Those for formulas are in one. Some characters are only written, but not read. -/
private def macros : Thunk (Std.HashMap Char String) := Thunk.mk fun _ =>
  let isForFormulas (name : String) : Bool := !name.startsWith "text" && !name.startsWith "guil"
  let symbols := (symbolTable.get ++ [("dots", '…')]).map fun (name, c) =>
    (c, if isForFormulas name then s!"\{$\\{name}$}" else s!"\\{name}\{}")
  let dashes := [('‐', "-"), ('‑', "-"), ('‒', "--"), ('–', "--"), ('—', "---")]
  let all := letterTable.get.map (fun (name, c) => (c, s!"\\{name}\{}")) ++ symbols ++ dashes
  .ofList (all.filter fun (c, _) => c.val >= 0x80 && !['£', '¶'].contains c)

private def accentMacros : Thunk (Std.HashMap Char String) := Thunk.mk fun _ =>
  .ofList (accentTable.get.map (fun (name, mark) => (mark, name)) ++ signs.map (fun (sign, mark) => (mark, .singleton sign)) ++
    [('\u030D', "|"), ('\u0333', "subdoublebar")])

/-- Puts the macros for marks around what they are on. A mark without a macro stays behind it. -/
private def addAccents (base : String) (marks : List Char) : String :=
  marks.foldl (init := base) fun text mark => (accentMacros.get[mark]?).elim (text.push mark) fun name => s!"\\{name}\{{text}}"

/-- Puts macros for marks around something of which the marks from the second one on are not on, but behind it. -/
private def addFirstAccent (base : String) : List Char → String
  | [] => base
  | mark :: marks => if accentMacros.get.contains mark then addAccents (base ++ addAccents "" marks) [mark] else addAccents base (mark :: marks)

/-- A character with its marks as macros. The dot of an i goes away. -/
private def withMacros (c : Char) (marks : List Char) : String :=
  if c == 'i' && marks.head?.any accentMacros.get.contains then addFirstAccent "\\i" marks
  else addAccents (macros.get.getD c (.singleton c)) marks

/-- A braced group with one letter in it and marks behind it: the letter with its own marks, the marks behind, and what follows. The
marks then use the braces of the group. -/
private def markedGroup? (group : List Char) : Option (String × List Char × List Char) := do
  let '{' :: c :: rest := group | none
  let (own, rest) := rest.span isMark
  let '}' :: rest := rest | none
  let (marks, rest) := rest.span isMark
  guard (Unicode.isLetter c && !marks.isEmpty)
  return (if own.isEmpty then macros.get.getD c (.singleton c) else withMacros c own, marks, rest)

end Decode

/-- Replaces characters by macros where there are any. -/
def encode (text : String) : String :=
  let rec go (rest : List Char) (result : String) (fuel : Nat) : String :=
    match fuel, rest with
    | 0, _ | _, [] => result
    | fuel + 1, c :: rest =>
      if let some (letter, marks, rest) := if c == '{' then Decode.markedGroup? (c :: rest) else none then
        go rest (result ++ Decode.addFirstAccent letter marks) fuel
      else
        let (marks, rest) := rest.span Decode.isMark
        go rest (if c.val < 0x80 && marks.isEmpty then result.push c else result ++ Decode.withMacros c marks) fuel
  let text := Unicode.nfd text
  Unicode.nfc (go text.toList "" text.length)

/-- Replaces macros by characters, and normalizes the text. -/
def decode (text : String) : String :=
  if !text.contains '\\' then Unicode.nfc text else
  let characters := (Unicode.nfd text).toList.toArray
  Unicode.nfc (.ofList (Decode.replaceAccents (Decode.replaceMacros characters)).toList)

end Biber

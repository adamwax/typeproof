import Font.OpenType.Lexicon

/-!
# Where a line can end

Languages without spaces between their words need other places for a line to end. Unicode's line breaking algorithm (Unicode
Standard Annex #14) finds them. The comments name its rules. XeTeX has them from ICU, which changes some for Chinese, Japanese
and Korean, and looks up the words of languages like Thai.
-/

namespace Font.OpenType

/-- What a character means for where a line can end. -/
enumeration LineClass where
  ai ak al ap «as» b2 ba bb bk cb cj cl cm cp cr eb em ex gl h2 h3 hh hl hy id «in» is jl jt jv lf nl ns nu op po pr qu ri sa
  sg sp sy vf vi wj xx zw zwj

/-- What the rules for a language have of their own. -/
structure LineRules where
  /-- Whether the quotation marks “ and ” are brackets, as in Chinese. -/
  hasBracketQuotes : Bool := false
  /-- Whether small kana can begin a line, as in Japanese. -/
  allowsSmallKana : Bool := false

namespace LineRules

/-- The rules for the language of a locale such as `zh` or `zh_Hant`. -/
def ofLocale (name : String) : LineRules :=
  match (name.takeWhile Char.isAlpha).toString.toLower with
  | "zh" => { hasBracketQuotes := true }
  | "ja" | "ko" => { allowsSmallKana := true }
  | _ => {}

end LineRules

namespace LineEnds

/-- For each run of characters its first one, their class, and whether they are as wide as an ideograph or belong to them. -/
private def runs : Thunk (Array UInt32 × Array (LineClass × Bool)) := .mk fun _ =>
  (Characters.rows (include_str "characters/breaks.txt") 2).map
    (fun row => (row[0]!, LineClass.all[(row[1]! / 2).toNat]!, row[1]! % 2 == 1)) |>.unzip

private def classOf (char : UInt32) : LineClass × Bool :=
  let (starts, classes) := runs.get
  classes[lastUpTo starts char]!

/-- A character with the marks on it, which the rules treat as one (LB9). -/
private structure Cluster where
  char : UInt32
  kind : LineClass
  isEastAsian : Bool
  /-- Where it ends in the text. -/
  stop : Nat
  /-- Whether its last mark is a zero width joiner. -/
  endsInJoiner : Bool := false
  /-- Whether it is the second letter of a flag. -/
  endsFlag : Bool := false

namespace Cluster

/-- The cluster that a character begins (LB1). -/
private def of (rules : LineRules) (char : UInt32) (stop : Nat) : Cluster :=
  let (kind, isEastAsian) := classOf char
  let kind := match kind with
    | .ai | .sg | .xx => .al
    | .cj => if rules.allowsSmallKana then .id else .ns
    | .sa => if (traits char).category.isMark then .cm else .al
    | .qu => if rules.hasBracketQuotes && char == 0x201C then .op else if rules.hasBracketQuotes && char == 0x201D then .cl else .qu
    | kind => kind
  { char, kind, isEastAsian, stop }

private def isAny (cluster : Cluster) (kinds : List LineClass) : Bool := kinds.contains cluster.kind

/-- Whether it opens a quotation. -/
private def isOpeningQuote (cluster : Cluster) : Bool := cluster.kind == .qu && (traits cluster.char).category == .pi

/-- Whether it closes a quotation. -/
private def isClosingQuote (cluster : Cluster) : Bool := cluster.kind == .qu && (traits cluster.char).category == .pf

/-- Whether it is a letter that others can be written below, or the circle that stands for one. -/
private def isAksara (cluster : Cluster) : Bool := cluster.isAny [.ak, .as] || cluster.char == 0x25CC

end Cluster

/-- The clusters of a text, the last one first. Marks without a letter before them are letters themselves (LB9, LB10). -/
private def clusters (rules : LineRules) (text : Array UInt32) : List Cluster :=
  text.size.fold (init := []) fun i _ found =>
    let cluster := Cluster.of rules text[i] (i + 1)
    let endsInJoiner := cluster.kind == .zwj
    if endsInJoiner || cluster.kind == .cm then
      match found with
      | last :: rest =>
        if last.isAny [.bk, .cr, .lf, .nl, .sp, .zw] then { cluster with kind := .al, isEastAsian := false, endsInJoiner } :: found
        else { last with stop := i + 1, endsInJoiner } :: rest
      | [] => [{ cluster with kind := .al, isEastAsian := false, endsInJoiner }]
    else { cluster with endsFlag := cluster.kind == .ri && found.head?.any fun last => last.kind == .ri && !last.endsFlag } :: found

/-- What stands before and after a place in a text, the nearest first. -/
private structure Place where
  before : List Cluster
  after : List Cluster

namespace Place

variable (place : Place)

/-- Whether the cluster before the place is of one kind and the one after it of another. -/
private def isBetween (before after : List LineClass) : Bool :=
  place.before.head?.any (·.isAny before) && place.after.head?.any (·.isAny after)

private def isBefore (kinds : List LineClass) : Bool := place.after.head?.any (·.isAny kinds)

private def isAfter (kinds : List LineClass) : Bool := place.before.head?.any (·.isAny kinds)

/-- What stands before the spaces that end at the place. -/
private def beforeSpaces : List Cluster := place.before.dropWhile (·.kind == .sp)

/-- What characters say that are there to end a line or to keep it together (LB4 to LB12a). -/
private def byMarks : Option Bool :=
  if place.isBetween [.cr] [.lf] then some false
  else if place.isAfter [.bk, .cr, .lf, .nl] then some true
  else if place.isBefore [.bk, .cr, .lf, .nl, .sp, .zw] then some false
  else if place.beforeSpaces.head?.any (·.kind == .zw) then some true
  else if place.before.head?.any (·.endsInJoiner) then some false
  else if place.isBefore [.wj] || place.isAfter [.wj, .gl] then some false
  else if place.isBefore [.gl] && !place.isAfter [.sp, .ba, .hy, .hh] then some false
  else none

/-- What punctuation says that spaces do not part from its text (LB13 to LB17). -/
private def byPunctuation : Option Bool :=
  let before := place.beforeSpaces
  if place.isBefore [.cl, .cp, .ex, .sy] then some false
  else if before.head?.any (·.kind == .op) || opensQuotation before then some false
  else if closesQuotation place.after then some false
  else if place.isBetween [.sp] [.is] && (place.after.drop 1).head?.any (·.kind == .nu) then some true
  else if place.isBefore [.is] then some false
  else if before.head?.any (·.isAny [.cl, .cp]) && place.isBefore [.ns] then some false
  else if before.head?.any (·.kind == .b2) && place.isBefore [.b2] then some false
  else none
where
  opensQuotation : List Cluster → Bool
    | quote :: before => quote.isOpeningQuote && before.head?.all (·.isAny [.bk, .cr, .lf, .nl, .op, .qu, .gl, .sp, .zw])
    | [] => false
  closesQuotation : List Cluster → Bool
    | quote :: after => quote.isClosingQuote &&
      after.head?.all (·.isAny [.sp, .gl, .wj, .cl, .qu, .cp, .ex, .is, .sy, .bk, .cr, .lf, .nl, .zw])
    | [] => false

/-- What quotation marks say. Only ideographs on both sides show which way they face (LB19, LB19a). -/
private def byQuotes : Option Bool :=
  let isEastAsian (clusters : List Cluster) : Bool := clusters.head?.any (·.isEastAsian)
  if place.isBefore [.qu] && (!place.after.head?.any (·.isOpeningQuote)
      || !isEastAsian place.before || !isEastAsian (place.after.drop 1)) then some false
  else if place.isAfter [.qu] && (!place.before.head?.any (·.isClosingQuote)
      || !isEastAsian place.after || !isEastAsian (place.before.drop 1)) then some false
  else none

/-- What hyphens and other characters say that belong to what is before or after them (LB20 to LB22). -/
private def byHyphens : Option Bool :=
  let first := (place.before.drop 1).head?
  if place.isBefore [.cb] || place.isAfter [.cb] then some true
  else if place.isBetween [.hy, .hh] [.al, .hl] && first.all (·.isAny [.bk, .cr, .lf, .nl, .sp, .zw, .cb, .gl]) then some false
  else if place.isBefore [.ba, .hh, .hy, .ns, .in] || place.isAfter [.bb] then some false
  else if place.isAfter [.hy, .hh] && first.any (·.kind == .hl) && !place.isBefore [.hl] then some false
  else none

/-- The kinds of characters that stay together when one of the second group follows one of the first (LB21b to LB30b). -/
private def pairs : List (List LineClass × List LineClass) :=
  let letters := [.al, .hl]
  let korean := [.jl, .jv, .jt, .h2, .h3]
  let pictures := [.id, .eb, .em]
  [(letters, letters), (letters, [.nu, .pr, .po]), ([.nu, .pr, .po, .is], letters), ([.sy], [.hl]),
    ([.pr, .po, .hy, .is], [.nu]), ([.pr], pictures), (pictures, [.po]), ([.pr], korean), (korean, [.po]),
    ([.jl], [.jl, .jv, .h2, .h3]), ([.jv, .h2], [.jv, .jt]), ([.jt, .h3], [.jt]), ([.eb], [.em])]

/-- Whether the place is inside a number, or between it and its unit (LB25). -/
private def isInNumber : Bool :=
  let endsNumber (before : List Cluster) : Bool := (before.dropWhile (·.isAny [.sy, .is])).head?.any (·.kind == .nu)
  let isAfterNumber := endsNumber place.before || place.isAfter [.cl, .cp] && endsNumber (place.before.drop 1)
  let startsNumber := match (place.after.map (·.kind)).take 3 with
    | [.op, .nu] | [.op, .nu, _] | [.op, .is, .nu] => true
    | _ => false
  endsNumber place.before && place.isBefore [.nu] || isAfterNumber && place.isBefore [.po, .pr]
    || place.isAfter [.po, .pr] && startsNumber

/-- Whether the place is inside a syllable of a script such as Balinese (LB28a). -/
private def isInSyllable : Bool :=
  match place.before, place.after with
  | before :: earlier, after :: later =>
    before.kind == .ap && after.isAksara || before.isAksara && after.isAny [.vf, .vi]
      || before.kind == .vi && earlier.head?.any (·.isAksara) && after.isAksara && after.kind != .as
      || before.isAksara && after.isAksara && later.head?.any (·.kind == .vf)
  | _, _ => false

/-- Whether the place is inside a word, a number, or a picture that several characters make (LB21b to LB30b). -/
private def isInWord : Bool :=
  let isNarrow (clusters : List Cluster) : Bool := clusters.head?.any (!·.isEastAsian)
  pairs.any (fun (before, after) => place.isBetween before after) || place.isInNumber || place.isInSyllable
    || place.isBetween [.al, .hl, .nu] [.op] && isNarrow place.after
    || place.isBetween [.cp] [.al, .hl, .nu] && isNarrow place.before
    || place.isBetween [.ri] [.ri] && !place.before.head?.any (·.endsFlag)
    || place.isBefore [.em] && place.before.head?.any fun { char, .. } =>
      let { category, isPictographic, .. } := traits char
      category == .cn && isPictographic

/-- Whether a line can end here. -/
private def isLineEnd : Bool :=
  (place.byMarks <|> place.byPunctuation <|> if place.isAfter [.sp] then some true else none
    <|> place.byQuotes <|> place.byHyphens).getD !place.isInWord

end Place

/-- Goes back through a text from a place on, and adds where a line can end to what has been found after it. -/
private def collect (after : List Cluster) (found : List Nat) : List Cluster → List Nat
  | [] => found
  | cluster :: before =>
    let place : Place := { before := cluster :: before, after }
    collect (cluster :: after) (if !after.isEmpty && place.isLineEnd then cluster.stop :: found else found) before

/-- Where words end inside of a part of a text that the rules keep together, if they have to be looked up. -/
private def wordEnds (text : Array UInt32) (start stop : Nat) : List Nat :=
  let scripts := (text.extract start stop).map fun char =>
    if (classOf char).1 == .sa then some (traits char).script else none
  let changes := (List.range scripts.size).filter fun i => i == 0 || scripts[i]! != scripts[i - 1]!
  (changes.zip (changes.drop 1 ++ [scripts.size])).flatMap fun (first, last) =>
    (scripts[first]!.bind Lexicon.ofScript?).elim [] (·.innerEnds text (start + last) (start + first))

end LineEnds

/-- The places in a text where a line can end, each as the number of characters before it. -/
def LineRules.lineEnds (rules : LineRules) (text : Array UInt32) : List Nat :=
  let ends := LineEnds.collect [] [] (LineEnds.clusters rules text)
  LineEnds.wordEnds text 0 (ends.headD text.size) ++ (ends.zip (ends.drop 1 ++ [text.size])).flatMap fun (start, stop) =>
    start :: LineEnds.wordEnds text start stop

end Font.OpenType

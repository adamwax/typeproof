import Index.Order

/-!
# Writing the finished index
-/

namespace Index

open scoped Bib

/-- Pages that are written together, such as `1--4`. -/
private structure Range where
  first : Page
  last : Page
  encap : ByteArray
  /-- Whether the author marked it. -/
  isExplicit : Bool := false

private def Range.of (entry : Entry) : Range :=
  { first := entry.page, last := entry.page, encap := entry.encap }

/-- The finished index as far as it is written, and what is still to be written for the current key. -/
private structure Output where
  /-- What messages call the file. -/
  name : ByteArray
  text : ByteArray := .empty
  lines : Nat := 0
  /-- How long the current line is. Line ends count here, too. -/
  column : Nat := 0
  warnings : Nat := 0
  /-- The entry before the current one. -/
  previous? : Option Entry := none
  /-- Whether that one is the only entry for its key so far. -/
  isOnly : Bool := true
  /-- Whether the current key has pages already. -/
  hasPages : Bool := false
  /-- The pages that are written next. -/
  range? : Option Range := none
  /-- The entry that opened a range which is still open. -/
  opening? : Option Entry := none

private abbrev OutputM := ReaderT Setting <| StateT Output IndexM

/-- Writes a text without looking at its line ends. -/
private def put (text : ByteArray) : OutputM Unit :=
  modify fun output => { output with text := output.text ++ text, column := output.column + text.size }

/-- Writes a text of the style, which can have several lines. -/
private def putLines (text : ByteArray) : OutputM Unit := do
  put text
  modify fun output => { output with lines := output.lines + lineEnds text }

/-- Counts the length of the current line from here on. -/
private def restartLine : OutputM Unit := modify ({ · with column := 0 })

/-- Complains about an entry. -/
private def warn (entry : Entry) (message : Message) : OutputM Unit := do
  let { name, lines, .. } ← get
  let place := s!", line = {entry.line}; output = "
  complain ["## Warning (input = ", entry.file, place, name, s!", line = {lines + 1})"] (message ++ [".\n".toUTF8])
  modify fun output => { output with warnings := output.warnings + 1 }

/-! ## Pages -/

/-- Writes a page number or a range. It goes to a new line if this one would become too long. -/
private def putPages (text encap : ByteArray) : OutputM Unit := do
  let style := (← read).style
  let text := if encap.isEmpty then text else style.encapPrefix ++ encap ++ style.encapInfix ++ text ++ style.encapSuffix
  if (← get).hasPages then put style.delimN
  if (← get).column + text.size > style.lineMax.toInt.toNat then
    putLines "\n"
    modify ({ · with column := style.indentLength.toInt.toNat })
    put style.indentSpace
  put text
  modify ({ · with hasPages := true })

/-- How a range is written. `previous` is the page of the last entry for it. -/
private def Range.text (style : Style) (range : Range) (previous : Page) : ByteArray :=
  let { first, last, isExplicit, .. } := range
  -- From a number of one kind to one of another kind, there are always many pages.
  let size := (first.distance? last).getD (if first.isInSectionOf last then 3 else 0)
  let sizeBefore := (first.distance? previous).getD (-1)
  if first.compare last == .eq then first.text
  else if !isExplicit && (sizeBefore < 1 || sizeBefore == 1 && style.suffix2p.isEmpty) then
    first.text ++ style.delimN ++ last.text
  else if size == 1 && !style.suffix2p.isEmpty then first.text ++ style.suffix2p
  else if size == 2 && !style.suffix3p.isEmpty then first.text ++ style.suffix3p
  else if size >= 2 && !style.suffixMp.isEmpty then first.text ++ style.suffixMp
  else first.text ++ style.delimR ++ last.text

/-- Writes the pages that are left. -/
private def putRange : OutputM Unit := do
  let { range?, previous?, .. } ← get
  if let some range := range? then
    putPages (range.text (← read).style ((previous?.map (·.page)).getD {})) range.encap
    modify ({ · with range? := none })

private def startRange (entry : Entry) : OutputM Unit := do
  putRange
  modify ({ · with range? := some (.of entry) })

private def extendRange (range : Range) (page : Page) : OutputM Unit :=
  modify ({ · with range? := some { range with last := page } })

/-- Whether an entry can be joined with the pages before it. -/
private def Range.isContinuedBy (range : Range) (entry : Entry) : Bool :=
  range.encap == entry.encap && range.last.firstKind? == entry.page.firstKind? && range.last.distance? entry.page == some 1

/-- Adds a page after others that are in no open range. -/
private def addPage (range? : Option Range) (entry : Entry) : OutputM Unit := do
  let { page, encap, .. } := entry
  match range? with
  | none => startRange entry
  | some range =>
    if range.last.compare page == .eq then
      if range.encap != encap then
        startRange entry
        warn entry ["Conflicting entries: multiple encaps for the same page under same key"]
    else if (← read).options.joinsPages && range.isContinuedBy entry then extendRange range page
    else startRange entry
  match entry.range? with
  | none => pure ()
  | some .opens => modify ({ · with opening? := some entry })
  | some .closes => warn entry ["Unmatched range closing operator ", ⟨#[(← read).style.rangeClose]⟩]

/-- Why a page cannot be in a range, or `none` if it can. `previous` is the page of the entry before. -/
private def Range.problem? (range : Range) (previous page : Page) : Option ByteArray :=
  if previous.firstKind? != page.firstKind? then
    some "Illegal range formation: starting & ending pages are of different types"
  else if !range.first.isInSectionOf page then
    some "Illegal range formation: starting & ending pages cross chap/sec breaks"
  else none

/-- Adds a page after an entry that opened a range. -/
private def addPageToOpen (range : Range) (previous : Page) (entry : Entry) : OutputM Unit := do
  let { page, encap, .. } := entry
  let closes := entry.range? matches some .closes
  if entry.range? matches some .opens then
    return ← warn entry ["Extra range opening operator ", ⟨#[(← read).style.rangeOpen]⟩]
  if closes then modify ({ · with opening? := none })
  if let some problem := range.problem? previous page then
    startRange entry
    return ← warn entry [problem]
  let isForeign := !encap.isEmpty && encap != range.encap
  if isForeign && closes then
    warn entry ["Range closing operator has an inconsistent encapsulator ", encap]
  else if isForeign then
    putPages page.text encap
    warn entry ["Inconsistent page encapsulator ", encap, " within range"]
  extendRange { range with isExplicit := true } page

/-- Writes what is left for a key, before another one or the end. -/
private def finishKey : OutputM Unit := do
  if let some opening := (← get).opening? then
    warn opening ["Unmatched range opening operator ", ⟨#[(← read).style.rangeOpen]⟩]
  putRange
  restartLine
  put (← read).style.delimT
  modify ({ · with opening? := none, hasPages := false })

/-! ## Keys -/

/-- What an entry is listed under: a group, and for words a letter. -/
private structure Heading where
  group : Group
  letter : UInt8

/-- The heading for an entry. Thai has vowels that are written before the consonant that they come after. A word with one of
them is listed under the consonant, unless it is the first in the index. -/
private def Heading.of (options : Options) (entry : Entry) (isFirst : Bool := false) : Heading :=
  let key := (entry.keys[0]?.map (·.sort)).getD .empty
  let text := plainText options key
  let first := text[0]?.getD 0
  let isVowel := options.isThai && !isFirst && first >= 0xe0 && first <= 0xe4
  { group := groupOf options key, letter := if isVowel then text[1]?.getD 0 else first }

/-- Whether another group starts after some entry. -/
private def Heading.startsAfter (options : Options) (heading before : Heading) : Bool :=
  let letter (heading : Heading) := if options.isThai then heading.letter else Bib.toLower heading.letter
  match before.group, heading.group with
  | _, .words => letter heading != letter before
  -- Only numbers with negative values come here, unless the order is German. They are listed with the words before them.
  | .words, .numbers => options.isGerman
  | before, group => before != group

/-- Writes the heading of a group, if the style has headings. -/
private def putHeading (heading : Heading) : OutputM Unit := do
  let style := (← read).style
  let isUpper := style.headingsFlag > 0
  if style.headingsFlag != 0 then
    putLines style.headingPrefix
    put <| match heading.group with
      | .symbols => if isUpper then style.symheadPositive else style.symheadNegative
      | .numbers => if isUpper then style.numheadPositive else style.numheadNegative
      | .words => ⟨#[(if isUpper then Bib.toUpper else Bib.toLower) heading.letter]⟩
    putLines style.headingSuffix
  restartLine

/-- What comes before a key. -/
private inductive Neighbour where
  /-- Another key on the same level, a parent with more than one entry, or nothing. -/
  | sibling
  /-- A parent with one entry. -/
  | parentWithPages
  | parentWithoutPages

private def Style.item (style : Style) : Nat → Neighbour → ByteArray
  | 0, _ => style.item0
  | 1, .sibling => style.item1
  | 1, .parentWithPages => style.item01
  | 1, .parentWithoutPages => style.itemX1
  | _, .sibling => style.item2
  | _, .parentWithPages => style.item12
  | _, .parentWithoutPages => style.itemX2

private def Style.keyDelimiter (style : Style) : Nat → ByteArray
  | 0 => style.delim0
  | 1 => style.delim1
  | _ => style.delim2

/-- Writes those keys of an entry that differ from the ones of the entry before. -/
private def putKeys (keys before : Array Key) : OutputM Unit := do
  let style := (← read).style
  let { isOnly, .. } ← get
  let shared := ((keys.zip before).takeWhile fun (a, b) => a == b).size
  for h : level in [shared:keys.size] do
    let neighbour :=
      if level > shared then .parentWithoutPages
      else if before.size == shared && isOnly then .parentWithPages
      else .sibling
    if level > shared then restartLine
    putLines (style.item level neighbour)
    put keys[level].text
  put (style.keyDelimiter (keys.size - 1))

private def putEntry (entry : Entry) : OutputM Unit := do
  let { options, style } ← read
  let { previous?, range?, opening?, .. } ← get
  match previous? with
  | none =>
    putHeading (.of options entry (isFirst := true))
    putKeys entry.keys #[]
    addPage none entry
  | some previous =>
    if previous.keys != entry.keys then
      finishKey
      let heading := Heading.of options entry
      if heading.startsAfter options (.of options previous) then
        putLines style.groupSkip
        putHeading heading
      putKeys entry.keys previous.keys
      addPage none entry
    else if let (some range, true) := (range?, opening?.isSome) then addPageToOpen range previous.page entry
    else addPage range? entry
  modify ({ · with previous? := some entry, isOnly := previous?.all (·.keys != entry.keys) })

/-- Writes the index. The entries have to be in order. `firstPage?` is the number for its first page. -/
def writeIndex (setting : Setting) (name : ByteArray) (firstPage? : Option ByteArray) (entries : Array Entry) :
    IndexM ByteArray := do
  let { style, .. } := setting
  say ["Generating output file ", name, "..."]
  let write : OutputM Unit := do
    putLines style.preamble
    if let some page := firstPage? then
      put (style.setpagePrefix ++ page ++ style.setpageSuffix)
      modify fun output => { output with lines := output.lines + style.setpageLines }
    for entry in entries, number in [0:entries.size] do
      putEntry entry
      progress number 1000
    finishKey
    putLines style.postamble
  let (_, { text, lines, warnings, .. }) ← (write.run setting).run { name }
  say [s!"done ({lines} lines written, {warnings} warning{if warnings == 1 then "" else "s"}).\n"]
  return text

end Index

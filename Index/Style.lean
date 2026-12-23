import Index.Page
import Index.Source

/-!
# Styles

A style file says how the raw index is written, and what goes around the parts of the finished one. It is a list of
specifiers with their values.
-/

namespace Index

open scoped Bib

/-- What a style can set, with the values for LaTeX. The names are those in the manual. -/
structure Style where
  -- How the raw index is written
  keyword : ByteArray := "\\indexentry"
  argOpen : UInt8 := '{'
  argClose : UInt8 := '}'
  level : UInt8 := '!'
  actual : UInt8 := '@'
  encap : UInt8 := '|'
  rangeOpen : UInt8 := '('
  rangeClose : UInt8 := ')'
  quote : UInt8 := '"'
  escape : UInt8 := '\\'
  pageCompositor : ByteArray := "-"
  -- What the finished index is made of
  preamble : ByteArray := "\\begin{theindex}\n"
  postamble : ByteArray := "\n\n\\end{theindex}\n"
  setpagePrefix : ByteArray := "\n  \\setcounter{page}{"
  setpageSuffix : ByteArray := "}\n"
  /-- How many lines the command for the first page takes, by the one of its two parts that came last. -/
  setpageLines : Nat := 2
  groupSkip : ByteArray := "\n\n  \\indexspace\n"
  headingsFlag : Int32 := 0
  headingPrefix : ByteArray := ""
  headingSuffix : ByteArray := ""
  symheadPositive : ByteArray := "Symbols"
  symheadNegative : ByteArray := "symbols"
  numheadPositive : ByteArray := "Numbers"
  numheadNegative : ByteArray := "numbers"
  item0 : ByteArray := "\n  \\item "
  item1 : ByteArray := "\n    \\subitem "
  item2 : ByteArray := "\n      \\subsubitem "
  item01 : ByteArray := "\n    \\subitem "
  itemX1 : ByteArray := "\n    \\subitem "
  item12 : ByteArray := "\n      \\subsubitem "
  itemX2 : ByteArray := "\n      \\subsubitem "
  delim0 : ByteArray := ", "
  delim1 : ByteArray := ", "
  delim2 : ByteArray := ", "
  delimN : ByteArray := ", "
  delimR : ByteArray := "--"
  delimT : ByteArray := ""
  encapPrefix : ByteArray := "\\"
  encapInfix : ByteArray := "{"
  encapSuffix : ByteArray := "}"
  suffix2p : ByteArray := ""
  suffix3p : ByteArray := ""
  suffixMp : ByteArray := ""
  precedence : Precedence := {}
  lineMax : Int32 := 72
  indentSpace : ByteArray := "\t\t"
  indentLength : Int32 := 16

def lineEnds (text : ByteArray) : Nat :=
  text.foldl (fun count c => if c == '\n' then count + 1 else count) 0

/-- What kind of value a specifier has, and what it sets. -/
private inductive Specifier where
  | string (set : Style → ByteArray → Style)
  /-- A part of the command for the first page. -/
  | setpage (get : Style → ByteArray) (set : Style → ByteArray → Style)
  | character (set : Style → UInt8 → Style)
  | flag (set : Style → Int32 → Style)
  /-- A number that has to be at least so large. -/
  | length (least : Int32) (set : Style → Int32 → Style)
  | precedence

private def specifiers : List (String × Specifier) := [
  ("actual", .character ({ · with actual := · })),
  ("arg_close", .character ({ · with argClose := · })),
  ("arg_open", .character ({ · with argOpen := · })),
  ("delim_0", .string ({ · with delim0 := · })),
  ("delim_1", .string ({ · with delim1 := · })),
  ("delim_2", .string ({ · with delim2 := · })),
  ("delim_n", .string ({ · with delimN := · })),
  ("delim_r", .string ({ · with delimR := · })),
  ("delim_t", .string ({ · with delimT := · })),
  ("encap", .character ({ · with encap := · })),
  ("encap_infix", .string ({ · with encapInfix := · })),
  ("encap_prefix", .string ({ · with encapPrefix := · })),
  ("encap_suffix", .string ({ · with encapSuffix := · })),
  ("escape", .character ({ · with escape := · })),
  ("group_skip", .string ({ · with groupSkip := · })),
  ("heading_prefix", .string ({ · with headingPrefix := · })),
  ("heading_suffix", .string ({ · with headingSuffix := · })),
  ("headings_flag", .flag ({ · with headingsFlag := · })),
  ("indent_length", .length 0 ({ · with indentLength := · })),
  ("indent_space", .string ({ · with indentSpace := · })),
  ("item_0", .string ({ · with item0 := · })),
  ("item_01", .string ({ · with item01 := · })),
  ("item_1", .string ({ · with item1 := · })),
  ("item_12", .string ({ · with item12 := · })),
  ("item_2", .string ({ · with item2 := · })),
  ("item_x1", .string ({ · with itemX1 := · })),
  ("item_x2", .string ({ · with itemX2 := · })),
  ("keyword", .string ({ · with keyword := · })),
  ("level", .character ({ · with level := · })),
  ("line_max", .length 1 ({ · with lineMax := · })),
  ("numhead_negative", .string ({ · with numheadNegative := · })),
  ("numhead_positive", .string ({ · with numheadPositive := · })),
  ("page_compositor", .string ({ · with pageCompositor := · })),
  ("page_precedence", .precedence),
  ("postamble", .string ({ · with postamble := · })),
  ("preamble", .string ({ · with preamble := · })),
  ("quote", .character ({ · with quote := · })),
  ("range_close", .character ({ · with rangeClose := · })),
  ("range_open", .character ({ · with rangeOpen := · })),
  ("setpage_prefix", .setpage (·.setpagePrefix) ({ · with setpagePrefix := · })),
  ("setpage_suffix", .setpage (·.setpageSuffix) ({ · with setpageSuffix := · })),
  ("suffix_2p", .string ({ · with suffix2p := · })),
  ("suffix_3p", .string ({ · with suffix3p := · })),
  ("suffix_mp", .string ({ · with suffixMp := · })),
  ("symhead_negative", .string ({ · with symheadNegative := · })),
  ("symhead_positive", .string ({ · with symheadPositive := · }))]

/-! ## Reading -/

private structure Progress where
  style : Style := {}
  precedence : ByteArray := "rnaRA"
  /-- The length that was read last. -/
  length : Int32 := 0
  specifiers : Nat := 0
  mistakes : Nat := 0

private abbrev StyleM := StateT Progress ReadM

/-- Reports a mistake at the current line, or as if only the lines before it had been read. -/
private def mistake (message : List ByteArray) (isAtLine : Bool := true) : StyleM Unit := do
  let { name, lines, .. } ← getThe Source
  modify fun progress => { progress with mistakes := progress.mistakes + 1 }
  complain ["** Input style error (file = ", name, s!", line = {if isAtLine then lines + 1 else lines})"] message

private def change (set : Style → Style) : StyleM Unit :=
  modify fun progress => { progress with style := set progress.style }

/-- Calls a function if the next character is the delimiter of a value. A comment can stand for the value. -/
private def delimited (delimiter : UInt8) (scan : StyleM Unit) : StyleM Unit := do
  if ← isNext delimiter then
    advance
    scan
  else
    unless ← isNext '%' do mistake ["No opening delimiter.\n"]
    skipLine

/-- Reads the rest of a string. Returns whether it is complete, too. -/
private partial def scanString (text : ByteArray := .empty) : StyleM (ByteArray × Bool) := do
  let some c ← take | return (text, false)
  if c == '"' then return (text, true)
  if c != '\\' then return ← scanString (text.push c)
  let some escaped ← takeEscaped | return (text, false)
  scanString (text.push (if escaped == 'n' then '\n' else if escaped == 't' then '\t' else escaped))

private def string (use : ByteArray → StyleM Unit) : StyleM Unit := delimited '"' do
  let (text, isComplete) ← scanString
  if isComplete then use (untilNull text) else mistake ["No closing delimiter in ", text, ".\n"] (isAtLine := false)

private def character (set : Style → UInt8 → Style) : StyleM Unit := delimited '\'' do
  if ← isNext '\'' then
    mistake ["Premature closing delimiter.\n"]
    return ← skipLine
  let first ← take
  if first.getD '\n' == '\n' then return ← mistake ["No character (premature EOF).\n"] (isAtLine := false)
  let value? ← if first == some '\\'.toUInt8 then takeEscaped else pure first
  if ← isNext '\'' then
    advance
    if let some value := value? then change (set · value)
  else
    mistake ["No closing delimiter or too many letters.\n"] (isAtLine := false)
    advance

/-- Reads a number, if there is one. One that does not fit into 64 bits becomes the nearest that does, and then loses all but
32 of them. -/
private def number? : StyleM (Option Int32) := do
  let isNegative ← isNext '-'
  if isNegative || (← isNext '+') then advance
  let digits ← readWhile Bib.isNumeric
  if digits.isEmpty then return none
  let size : Int := digits.foldl (fun value c => value * 10 + (c - '0').toNat) 0
  return some (.ofInt (if isNegative then max (-2 ^ 63) (-size) else min (2 ^ 63 - 1) size))

/-- Reads a length. If there is none, the last one is taken again. -/
private def length (name : String) (least : Int32) (set : Style → Int32 → Style) : StyleM Unit := do
  let value := (← number?).getD (← getThe Progress).length
  modify ({ · with length := value })
  if value >= least then return ← change (set · value)
  let what := if least == 0 then "nonnegative" else "positive"
  mistake [s!"{name} must be {what} (got {value})"] (isAtLine := false)

/-- Reads the value of a specifier. -/
private def scanValue (name : String) : Specifier → StyleM Unit
  | .string set => string fun text => change (set · text)
  | .setpage get set => do
    string fun text => change (set · text)
    change fun style => { style with setpageLines := lineEnds (get style) }
  | .character set => character set
  | .flag set => do if let some value ← number? then change (set · value)
  | .length least set => length name least set
  | .precedence => string fun text => modify ({ · with precedence := text })

/-- Reads the next specifier with its value. -/
private def scanSpecifier : StyleM Unit := do
  let name := Bib.lowerCase (untilNull (← readWhile (!isSpace ·)))
  if (← take).isNone then mistake ["No attribute for specifier ", name, " (premature EOF)\n"] (isAtLine := false)
  let { lines, .. } ← getThe Source
  discard <| readWhile isSpace
  let before := (← getThe Progress).mistakes
  match specifiers.find? (·.1.toUTF8 == name) with
  | some (name, specifier) =>
    -- Lines without anything before a number do not count.
    if specifier matches .flag .. | .length .. then modifyThe Source ({ · with lines })
    scanValue name specifier
  | none =>
    mistake ["Unknown specifier ", name, ".\n"]
    skipLine
  modify fun progress => { progress with specifiers := progress.specifiers + 1 }
  if (← getThe Progress).mistakes == before then progress 0 1

/-- Reads the specifiers. -/
private partial def scanStyle : StyleM Unit := do
  discard <| readWhile isSpace
  if (← peek).isNone then return
  if ← isNext '%' then skipLine else scanSpecifier
  scanStyle

/-- Checks what has to fit together. -/
private def checkStyle : StyleM Unit := do
  let { style, precedence, .. } ← getThe Progress
  match Precedence.of precedence with
  | .ok precedence => change ({ · with precedence })
  | .error message =>
    change ({ · with precedence := { specification := precedence } })
    modifyThe Source fun source => { source with lines := source.lines + 1 }
    mistake [message, "\n"] (isAtLine := false)
  if style.quote == style.escape then
    mistake ["Quote and escape symbols must be distinct (both `", ⟨#[style.quote]⟩, "' now).\n"] (isAtLine := false)
    let { quote, escape, .. } : Style := {}
    change ({ · with quote, escape })

/-- Reads a style file. -/
def Style.read (source : Source) : IndexM Style := do
  say ["Scanning style file ", source.name]
  let ((_, { style, specifiers, mistakes, .. }), _) ← ((scanStyle *> checkStyle).run {}).run source
  say [s!"done ({(specifiers : Int) - mistakes} attributes redefined, {mistakes} ignored).\n"]
  return style

end Index

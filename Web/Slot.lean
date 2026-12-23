import Web.Editor

/-! Finds out what is being typed at the caret, for offering how it could go on. -/

namespace Web

/-- What belongs in a place in the source. -/
inductive Subject where
  | command
  /-- The environment that a `\begin` starts. -/
  | environment
  /-- The environment that an `\end` closes. -/
  | ending
  | label
  | publication
  /-- A file of the project with one of these extensions, or with any if there are none. The extension `dropped` is not
  written. -/
  | file (extensions : List String) (dropped : String := "")
  | package
  | documentClass
  | bibliographyStyle
deriving BEq, Repr, Inhabited

/-- A word that is being typed. -/
structure Slot where
  subject : Subject
  /-- Where the word starts. That of a command starts with its backslash. -/
  start : Nat
  word : String
  /-- Whether the word is only named here, so that no arguments follow it. -/
  isNamed : Bool := false
  /-- Whether a comma and another name can come after it. -/
  isListed : Bool := false
deriving BEq, Repr, Inhabited

namespace Slot

/-- How far back a command is looked for that has its argument at the caret. -/
private def reach : Nat := 600

/-- The longest word that is completed. -/
private def longestWord : Nat := 80

private def isBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'

/-- Commands that define the command after them. -/
private def isDefining (name : String) : Bool :=
  ["newcommand", "providecommand", "DeclareRobustCommand", "NewDocumentCommand", "ProvideDocumentCommand",
    "DeclareDocumentCommand", "DeclareMathOperator", "DeclarePairedDelimiter", "newif", "newlength", "newsavebox", "def",
    "gdef", "edef", "xdef", "let"].contains name

private def isRedefining (name : String) : Bool := ["renewcommand", "RenewDocumentCommand"].contains name

/-- The pictures that LaTeX can show, by their extensions. -/
def images : List String := ["pdf", "png", "jpg", "jpeg", "eps"]

/-- What belongs into an argument of a command. `before` counts the arguments in braces before it. -/
def subject? (command : String) (before : Nat) : Option Subject :=
  let isCitation := command.contains "cite" || command.contains "Cite"
  match command, before with
  | "begin", 0 => some .environment
  | "end", 0 => some .ending
  | "includegraphics", 0 | "includepdf", 0 => some (.file images)
  | "includesvg", 0 => some (.file ["svg"] "svg")
  | "input", 0 | "include", 0 | "includeonly", 0 | "subfile", 0 | "import", 1 | "subimport", 1 => some (.file ["tex", "tikz", "pgf"] "tex")
  | "lstinputlisting", 0 | "verbatiminput", 0 | "inputminted", 1 => some (.file [])
  | "bibliography", 0 => some (.file ["bib"] "bib")
  | "addbibresource", 0 => some (.file ["bib"])
  | "usepackage", 0 | "RequirePackage", 0 => some .package
  | "documentclass", 0 | "LoadClass", 0 => some .documentClass
  | "bibliographystyle", 0 => some .bibliographyStyle
  | "href", _ | "citestyle", _ | "setcitestyle", _ | "defcitealias", _ => none
  | _, 0 =>
    if isCitation || command == "bibentry" then some .publication
    else if command.endsWith "ref" || command.endsWith "refrange" then some .label
    else none
  | _, _ =>
    if isCitation && command.endsWith "cites" then some .publication
    else if command.endsWith "refrange" then some .label
    else none

/-- Goes back over a group whose closing mark was just passed. The text is given from its end. -/
private def dropGroup (opening closing : Char) (depth : Nat := 0) : List Char → List Char
  | [] => []
  | c :: before =>
    if c == opening then if depth = 0 then before else dropGroup opening closing (depth - 1) before
    else if c == closing then dropGroup opening closing (depth + 1) before
    else dropGroup opening closing depth before

/-- The command whose next argument would come here, and how many in braces it has already. The multiple citations of
biblatex also have some in parentheses. The text is given from its end. -/
private partial def commandBefore (before : List Char) (count : Nat := 0) : Option (String × Nat) :=
  match before.dropWhile isBlank with
  | ']' :: before => commandBefore (dropGroup '[' ']' 0 before) count
  | ')' :: before => commandBefore (dropGroup '(' ')' 0 before) count
  | '}' :: before => commandBefore (dropGroup '{' '}' 0 before) (count + 1)
  | '*' :: before => named before
  | before => named before
where
  named (before : List Char) : Option (String × Nat) :=
    match before.span Char.isAlpha with
    | ([], _) => none
    | (name, '\\' :: _) => some (String.ofList name.reverse, count)
    | _ => none

/-- The innermost argument that is open here: its command, how many arguments that has before it, whether this one is in
brackets, and what it says so far. The text is given from its end. -/
private def argumentAround (inside : List Char) : List Char → (depth : Nat := 0) → Option (String × Nat × Bool × List Char)
  | [], _ => none
  | c :: before, depth =>
    if c == '}' then argumentAround (c :: inside) before (depth + 1)
    else if c == '{' then
      if depth = 0 then (commandBefore before).map fun (name, count) => (name, count, false, inside)
      else argumentAround (c :: inside) before (depth - 1)
    else if c == '[' && depth = 0 && commandBefore before == some ("hyperref", 0) then some ("hyperref", 0, true, inside)
    else argumentAround (c :: inside) before depth

/-- The text up to the caret from the last empty line on, given from its end. -/
private def paragraph : List Char → List Char
  | '\n' :: '\n' :: _ | [] => []
  | c :: before => c :: paragraph before

/-- Whether the caret is in a comment or in text that TeX takes as it is. -/
private def isOutside (sheet : Sheet) (position : Nat) : Bool :=
  let line := sheet.buffer.lineAt position
  let text := sheet.buffer.line line
  let index := (text.take (position - sheet.buffer.lineStart line)).copy.utf8ByteSize
  let tokens := Highlight.tokens sheet.lines.language text (sheet.lines.info line).state
  match tokens.find? (index ≤ ·.stop) with
  | some token => token.style == .comment || token.style == .verbatim
  | none => false

private def commandAt (before : List Char) (position : Nat) : Option Slot := do
  let (letters, before) := before.span Char.isAlpha
  let '\\' :: before := before | none
  -- After an even number of them, the last backslash starts no command.
  guard ((before.takeWhile (· == '\\')).length % 2 == 0)
  let slot : Slot := {
    subject := .command, start := position - letters.length - 1, word := "\\" ++ String.ofList letters.reverse }
  let around := match before with
    | '{' :: before => commandBefore before
    | _ => commandBefore before
  match around with
  | some (name, 0) =>
    if isDefining name then none else some { slot with isNamed := isRedefining name }
  | _ => some slot

private def argumentAt (before : List Char) (position : Nat) : Option Slot := do
  let (command, count, isBracket, inside) ← argumentAround [] before
  let subject ← if isBracket then some .label else subject? command count
  let last := (inside.reverse.takeWhile (· != ',')).reverse.dropWhile isBlank
  guard (last.length ≤ longestWord && !last.contains '\\')
  let isListed := subject == .publication || subject == .package ||
    ["bibliography", "includeonly", "cref", "Cref", "cpageref", "Cpageref", "labelcref"].contains command
  return { subject, start := position - last.length, word := String.ofList last, isListed }

/-- What is being typed at a place in the source, if it can be completed. -/
def at? (sheet : Sheet) (position : Nat) : Option Slot := do
  guard (sheet.lines.language == .tex)
  let before := paragraph (sheet.buffer.slice (position - reach) position).toList.reverse
  let slot ← commandAt before position <|> argumentAt before position
  guard !(isOutside sheet position)
  return slot

/-- Whether a word goes on after the caret, so that it was not typed just now. -/
def goesOn (slot : Slot) (next : Option Char) : Bool :=
  next.any fun c => match slot.subject with
    | .command => c.isAlpha
    | _ => Sheet.classOf c == .word || ":-_./+*".contains c

/-- Where the word at a position ends. -/
def stop (slot : Slot) (sheet : Sheet) (position : Nat) : Nat :=
  sheet.seek (fun c => !slot.goesOn (some c)) position

end Slot

end Web

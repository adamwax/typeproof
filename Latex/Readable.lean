import Latex.Common
import Latex.Letters
import Latex.Signature

namespace Latex

/-- Commands whose argument is no part of the text around it. -/
private def isAside (name : String) : Bool :=
  name.endsWith "index" || ["begin", "end", "label", "footnote", "footnotemark", "thanks", "vspace", "hspace", "cite", "href",
    "hyperlink", "hypertarget", "includegraphics"].contains name

/-- Commands in formulas that say how something looks, and not what it is. -/
private def isStyle (name : String) : Bool :=
  ["left", "right", "big", "Big", "bigl", "bigr", "Bigl", "Bigr", "limits", "nolimits", "displaystyle", "textstyle", "mathbb",
    "mathcal", "mathbf", "mathrm", "mathfrak", "mathscr", "mathsf", "mathit", "boldsymbol", "bm", "rm", "bf", "it", "cal", "hat",
    "check", "tilde", "bar", "vec", "dot", "ddot", "widehat", "widetilde", "overline", "underline"].contains name

/-- Functions, whose names are part of a formula. -/
private def isFunction (name : String) : Bool :=
  ["sin", "cos", "tan", "log", "ln", "exp", "max", "min", "sup", "inf", "lim", "det", "dim", "ker", "deg", "arg", "Pr",
    "gcd"].contains name

private def pairs : List String → List (String × String)
  | name :: symbol :: rest => (name, symbol) :: pairs rest
  | _ => []

/-- Headings that a class writes in the language of the document. -/
private def names : List (String × String) := [
  ("refname", "References"), ("bibname", "Bibliography"), ("contentsname", "Contents"), ("abstractname", "Abstract"),
  ("appendixname", "Appendix"), ("indexname", "Index")]

/-- Commands that stand for characters or for words. -/
private def symbols : Std.HashMap String String := .ofList <|
  names ++ ["quad", "qquad", "newline", "linebreak"].map (·, " ") ++ pairs ("dots … ldots … cdots ⋯ textendash – textemdash — \
    LaTeX LaTeX TeX TeX copyright © S § P ¶ alpha α beta β gamma γ delta δ epsilon ϵ varepsilon ε zeta ζ eta η theta θ \
    vartheta ϑ iota ι kappa κ lambda λ mu μ nu ν xi ξ pi π rho ρ varrho ϱ sigma σ varsigma ς tau τ upsilon υ phi ϕ \
    varphi φ chi χ psi ψ omega ω Gamma Γ Delta Δ Theta Θ Lambda Λ Xi Ξ Pi Π Sigma Σ Upsilon Υ Phi Φ Psi Ψ Omega Ω \
    ell ℓ hbar ℏ infty ∞ partial ∂ nabla ∇ sum ∑ prod ∏ int ∫ sqrt √ times × cdot · ast ∗ star ⋆ circ ∘ pm ± otimes ⊗ \
    oplus ⊕ cup ∪ cap ∩ in ∈ subset ⊂ subseteq ⊆ le ≤ leq ≤ ge ≥ geq ≥ ne ≠ neq ≠ sim ∼ simeq ≃ approx ≈ cong ≅ \
    equiv ≡ forall ∀ exists ∃ to → rightarrow → leftarrow ← mapsto ↦ implies ⇒ iff ⇔ langle ⟨ rangle ⟩ mid | \
    prime ′ dagger † blacksquare ■ square □ textbullet • textbackslash \\ textasciitilde ~".splitOn " ")

/-- What is in the braces that come next, and what follows them. -/
private def group : List Char → List Char × List Char
  | '{' :: rest => go rest 0 []
  | rest => ([], rest)
where
  go : List Char → Nat → List Char → List Char × List Char
    | '\\' :: c :: rest, depth, inside => go rest depth (c :: '\\' :: inside)
    | '{' :: rest, depth, inside => go rest (depth + 1) ('{' :: inside)
    | '}' :: rest, 0, inside => (inside.reverse, rest)
    | '}' :: rest, depth + 1, inside => go rest depth ('}' :: inside)
    | c :: rest, depth, inside => go rest depth (c :: inside)
    | [], _, inside => (inside.reverse, [])

/-- What follows the options that come next, if there are any. -/
private def dropOptions : List Char → List Char
  | '[' :: rest => go rest 0
  | rest => rest
where
  go : List Char → Nat → List Char
    | '\\' :: _ :: rest, depth => go rest depth
    | '{' :: rest, depth => go rest (depth + 1)
    | '}' :: rest, depth => go rest (depth - 1)
    | ']' :: rest, 0 => rest
    | _ :: rest, depth => go rest depth
    | [], _ => []

/-- What follows the arguments that are only for TeX, such as the color of some words. -/
private def dropSettings : List (Option Role) → List Char → List Char
  | some .setting :: arguments, rest@('{' :: _) => dropSettings arguments (group rest).2
  | _, rest => rest

/-- The letter that an accent is for, and what follows it. It can be in braces, and be a `\i` without its dot. -/
private def accented : List Char → Option (Char × List Char)
  | '{' :: '\\' :: c :: '}' :: rest => if c == 'i' || c == 'j' then some (c, rest) else none
  | '{' :: c :: '}' :: rest => some (c, rest)
  | '\\' :: c :: rest => if c == 'i' || c == 'j' then some (c, rest.dropWhile (· == ' ')) else none
  | c :: rest => if c.isAlpha then some (c, rest) else none
  | [] => none

/-- The character that a `\char` asks for by its number, or by itself after a backquote, and what follows it. -/
private def numbered : List Char → Option (Char × List Char)
  | '`' :: '\\' :: c :: rest | '`' :: c :: rest => some (c, rest)
  | '\'' :: rest => number 8 rest
  | '"' :: rest => number 16 rest
  | rest => number 10 rest
where
  number (base : Nat) (rest : List Char) : Option (Char × List Char) :=
    let (digits, rest) := rest.span fun c => c.isDigit || base == 16 && 'A' ≤ c && c ≤ 'F'
    let value := digits.foldl (init := 0) fun value c => value * base + if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'A'.toNat + 10
    if digits.isEmpty then none else some (Char.ofNat value, if rest.head? == some ' ' then rest.tail else rest)

/-- Whether a byte is the same in source and once it is typeset, wherever it stands. -/
private def isPlain (byte : UInt8) : Bool :=
  (0x61 ≤ byte && byte ≤ 0x7A) || (0x41 ≤ byte && byte ≤ 0x5A) || (0x30 ≤ byte && byte ≤ 0x39) || byte == 0x2C || byte == 0x2E ||
    0x80 ≤ byte

/-- What a piece of source says once it is typeset, as far as that can be told without TeX. Formulas stay as they are
written, but without backslashes and braces, and a reference is the name of its label. -/
partial def readable (source : String) : String :=
  if Web.Text.scan source (!isPlain ·) 0 == source.utf8ByteSize then source
  else (go source.toList false "").trimAsciiEnd.copy
where
  space (out : String) : String := if out.isEmpty || out.endsWith " " then out else out.push ' '
  accent (mark : Char) (rest : List Char) (isMath : Bool) (out : String) : String :=
    match accented (rest.dropWhile (· == ' ')) with
    | some (letter, rest) => go rest isMath (out.push ((withAccent? mark letter).getD letter))
    | none => go rest isMath out
  command (rest : List Char) (isMath : Bool) (out : String) : String :=
    let (name, after) := rest.span Char.isAlpha
    match name, rest with
    | [], c :: rest =>
      if c == '\\' then go (if rest.head? == some '*' then rest.tail else rest) isMath (space out)
      else if c == ',' || c == ' ' || c == ';' || c == ':' || c == '\n' then go rest isMath (space out)
      else if c == '-' || c == '/' || c == '!' || c == '@' then go rest isMath out
      else if c == '(' || c == '[' then go rest true out
      else if c == ')' || c == ']' then go rest false out
      else if isAccent (String.singleton c) then accent c rest isMath out
      else go rest isMath (out.push c)
    | [], [] => out
    | _, _ =>
      let name := String.ofList name
      let signature? := signature? name
      let next := after.dropWhile (·.isWhitespace)
      let next := if isAside name || signature?.any (·.option == some .setting) then dropOptions next else next
      if isAccent name && !isMath then accent (name.front) next isMath out
      else if let some letter := special? name then go next isMath (out ++ letter)
      else if name == "xspace" then go after isMath out
      else if let (true, some (c, rest)) := (name == "char", numbered next) then go rest isMath (out.push c)
      else if let some symbol := symbols[name]? then go next isMath (out ++ symbol)
      else if isAside name then go (group next).2 isMath out
      else if name == "texorpdfstring" then
        -- The second argument is what it says where nothing can be typeset. Some authors leave that empty.
        let (typeset, rest) := group next
        let (plain, rest) := group (rest.dropWhile (·.isWhitespace))
        go ((if plain.all (·.isWhitespace) then typeset else plain) ++ rest) isMath out
      else if isMath && name.endsWith "frac" then
        let (above, rest) := group next
        go (above ++ '/' :: rest) isMath out
      else if isMath && !isStyle name && (isFunction name || after.head? != some '{') then go after isMath (out ++ name)
      else go (dropSettings (signature?.elim [] (·.arguments)) next) isMath out
  go (rest : List Char) (isMath : Bool) (out : String) : String :=
    match rest with
    | [] => out
    | '\\' :: rest => command rest isMath out
    | '$' :: rest => go rest (!isMath) out
    | '{' :: rest | '}' :: rest => go rest isMath out
    | '~' :: rest => go rest isMath (space out)
    | '%' :: rest => go (rest.dropWhile (· != '\n')) isMath out
    | '-' :: '-' :: '-' :: rest => go rest isMath (out.push '—')
    | '-' :: '-' :: rest => go rest isMath (out.push '–')
    | '`' :: '`' :: rest => go rest isMath (out.push '“')
    | '\'' :: '\'' :: rest => go rest isMath (out.push '”')
    | '`' :: rest => go rest isMath (out.push '‘')
    | '\'' :: rest => go rest isMath (out.push (if isMath then '\'' else '’'))
    | c :: rest => go rest isMath (if c.isWhitespace then space out else out.push c)

private def commonNames : Std.HashSet String := .ofArray (common.map (·.name))

/-- Whether a source has commands that few people know. Only their definitions explain what readers see of them. -/
def hasOwnCommands (source : String) : Bool :=
  ((source.splitOn "\\").drop 1).any fun piece =>
    let name := (piece.takeWhile Char.isAlpha).copy
    1 < name.length && !["texorpdfstring", "char", "xspace"].contains name && !commonNames.contains s!"\\{name}" && !symbols.contains name &&
      !isAside name && !isStyle name && !isFunction name && (special? name).isNone && (signature? name).isNone

/-- A text cut to a length that fits on a line. -/
def shortened (text : String) (length : Nat := 120) : String :=
  if text.length ≤ length then text else (text.take length).trimAsciiEnd.copy ++ "…"

end Latex

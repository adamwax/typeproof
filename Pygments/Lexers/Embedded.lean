import Pygments.Lexer

/-!
# Texts with code in other languages

The text says which language that is, as a name or as a MIME type.
-/

namespace Pygments

variable {σ : Type}

/-- Adds a part of the text as code for a lexer. Without one, the part is a single token. -/
private def emitCode (lexer? : Option String) (type : TokenType) (start stop : Nat) (options : Options := []) : RuleM σ Unit := do
  match lexer? with
  | some name => emitAll (← runLexer { name, options, states := ["root"] } (textBetween (← get).text start stop)) start
  | none => emit type start stop

/-- Adds groups of a match. That with the number `code` is for a lexer. -/
private def emitWithCode (lexer? : Option String) (code : Nat) (types : List (Nat × TokenType)) (m : Match) (options : Options := []) :
    RuleM σ Unit := do
  for (number, type) in types do
    let some (start, stop) := m.groups.get? number | continue
    if number == code then emitCode lexer? type start stop options else emit type start stop

/-! ## Markup -/

def markdown : Lexer := fun options states text =>
  runTable "MarkdownLexer" options states text () fun _ _ m => do
    let mark : TokenType := "Literal.String.Backtick"
    emitWithCode (lexerName? (← m.text 2)) 7 (m := m) [
      (1, mark), (2, mark), (4, "Text.Whitespace"), (5, "Text"), (6, "Text.Whitespace"), (7, "Literal.String"), (9, mark)]

def tiddlyWiki : Lexer := fun options states text =>
  let type : TokenType := "Literal.String"
  runTable "TiddlyWiki5Lexer" options states text () fun _ { name, .. } m => do
    if name == "_handle_cssblock" then emitWithCode "CssLexer" 3 [(1, type), (2, type), (3, type), (4, type)] m
    else emitWithCode (lexerName? (← m.text 2)) 4 [(1, type), (2, type), (3, "Text"), (4, type), (5, type)] m

/-- In reStructuredText, code is indented. Its lexer does not get to see that. -/
def reStructuredText : Lexer := fun options states text =>
  runTable "RstLexer" options states text () fun _ _ m => do
    emitGroups ["Punctuation", "Text", "Operator.Word", "Punctuation", "Text", "Keyword", "Text"] m
    let (start, stop) := m.place 8
    let some name := lexerName? (← m.text 6).trimAscii.copy | emit "Literal.String" start m.stop
    let mut code := ""
    let mut indents := #[]
    for line in linesOf (textBetween text start m.stop) lineEnds do
      let length := if line.utf8ByteSize > stop - start then stop - start else 0
      indents := indents.push (code.utf8ByteSize, tokensOf [("Text", textBetween line 0 length)])
      code := code ++ textBetween line length line.utf8ByteSize
    emitAll (insertInto (← runLexer { name, states := ["root"] } code) indents) start

/-- The end of a tag, which is not the end of a comment. -/
private def tagEnd : Thunk Regex := pattern r"(?:[^>]|(?<=--)>)*+>"

private def languageAttribute : Thunk Regex := pattern r#"\blang=("|'|)(\w+)(\1)"#

/-- In a wiki, a tag for code says the language as an attribute, and so does one for scores. -/
def wikitext : Lexer := fun options states text =>
  runTable "WikitextLexer" options states text () fun _ { name, .. } m => do
    let content ← m.text
    let attributes (text : String) := runLexer { name := "WikitextLexer", options, states := ["root", "attr"] } text
    let some { stop, .. } ← matchAt? tagEnd content | emitAll (← attributes content) m.start
    let start := textBetween content 0 (stop - 1)
    emitAll (← attributes start) m.start
    emit "Punctuation" (m.start + stop - 1) (m.start + stop)
    let language? := (← matchesIn languageAttribute start).back?.map fun m => let (first, last) := m.place 2; textBetween start first last
    let lexer? := if name == "handle_score" then (if language?.getD "lilypond" == "lilypond" then some "LilyPondLexer" else none)
      else language?.bind lexerName?
    emitCode lexer? "Text" (m.start + stop) m.stop

/-! ## Languages with strings that are code -/

def arturo : Lexer := fun options states text =>
  runTable "ArturoLexer" options states text () fun _ _ m => do
    emitWithCode (lexerName? (← m.text 3)) 5 (m := m) [
      (1, "Literal.String.Double"), (2, "Literal.String.Interpol"), (3, "Literal.String.Interpol"), (4, "Text.Whitespace"),
      (5, "Literal.String"), (6, "Literal.String.Double")]

private def functionLanguage : Thunk Regex := pattern r"\s+LANGUAGE\s+'?(\w+)'?" { ignoresCase := true }
private def doStatement : Thunk Regex := pattern r"\bDO\b" { ignoresCase := true }

/-- The lexer for functions of PostgreSQL in a language. In front of the usual name can be a `pl`, and behind it a `u`. -/
private def functionLexer? (language : String) : Option String :=
  let short := (language.dropPrefix "pl").copy
  if language.toLower == "sql" then some "PostgresLexer"
  else [language, short, (language.dropSuffix "u").copy, (short.dropSuffix "u").copy].findSome? lexerName?

/-- A function is a string in SQL. Its language is behind it or in front of it. -/
def postgres (name : String) : Lexer := fun options states text =>
  runTable name options states text () fun _ _ m => do
    let before (length : Nat) := ((textBetween text 0 m.start).takeEnd length).copy
    let after := ((textBetween text m.stop text.utf8ByteSize).take 100).copy
    let languageIn (text : String) (m : Match) : Option String :=
      let (start, stop) := m.place 1
      functionLexer? (textBetween text start stop)
    let lexer? ← match ← matchAt? functionLanguage after with
      | some m => pure (languageIn after m)
      | none => match (← matchesIn functionLanguage (before 100)).back? with
        | some m => pure (languageIn (before 100) m)
        | none => pure (if (← matchesIn doStatement (before 25)).isEmpty then none else some "PlPgsqlLexer")
    let (quote, delimiter) : TokenType × TokenType := ("Literal.String", "Literal.String.Delimiter")
    emitWithCode lexer? 4 (options := options) (m := m) [
      (1, quote), (2, delimiter), (3, quote), (4, quote), (5, quote), (6, delimiter), (7, quote)]

/-! ## Messages -/

/-- The lexer for a MIME type. That for `application/problem+json` is the one for `application/json`. -/
private def contentLexer? (type : String) : Option String :=
  let general := do s!"{(← (type.splitOn "/").dropLast.getLast?)}/{← (type.splitOn "+").getLast?}"
  (lexerForMimeType? type).or (if type.contains '+' then general.bind lexerForMimeType? else none)

/-- The rules remember the content type. -/
def http : Lexer := fun options states text =>
  runTable "HttpLexer" options states text "" fun _ { name, .. } m => do
    match name with
    | "header_callback" =>
      emitGroups ["Name.Attribute", "Text", "Operator", "Text", "Literal", "Text"] m
      if (← m.text 1).toLower == "content-type" then
        let value ← m.text 5
        remember fun _ => (value.takeWhile (· != ';')).trimAscii.copy
    | "continuous_header_callback" => emitGroups ["Text", "Literal", "Text"] m
    | _ => emitCode (contentLexer? (← get).memory) "Text" m.start m.stop

/-- What the headers of a mail say about the rest of it. -/
private structure Mail where
  contentType : String := "text/plain"
  encoding : String := ""
  /-- What is between its parts. -/
  boundary : String := ""

private def emitPart (start stop : Nat) : RuleM Mail Unit := do
  let { text, memory := { contentType, encoding, .. }, .. } ← get
  let isReadable := ["", "8bit", "7bit", "quoted-printable"].contains encoding
    && !(textBetween text start stop).all Char.isWhitespace
  emitCode (if isReadable then lexerForMimeType? contentType else none) "Other" start stop

/-- Adds the body of a mail, part by part if it has several. Text in front of the first one, and behind the last one, is for
programs that do not know about parts. -/
private def emitBody (m : Match) : RuleM Mail Unit := do
  let { text, memory := { contentType, boundary, .. }, .. } ← get
  let mut position := m.start
  if (← m.text).startsWith "\n" then
    emit "Text.Whitespace" position (position + 1)
    position := position + 1
  if !contentType.startsWith "multipart" || boundary.isEmpty then return ← emitPart position m.stop
  let mut start := position
  let mut hasPart := false
  for line in linesOf (textBetween text position m.stop) do
    let stop := position + line.utf8ByteSize
    if line == s!"--{boundary}\n" || line == s!"--{boundary}--\n" then
      if hasPart then emitPart start position else emit "Text" start position
      emit "Literal.String.Delimiter" position stop
      hasPart := true
      start := stop
    position := stop
  if start < m.stop then emit "Text" start m.stop

def mail : Lexer := fun options states text =>
  runTable "MIMELexer" options states text ({} : Mail) fun go { name, .. } m => do
    match name with
    | "get_header_tokens" =>
      let field := (← m.text 1).toLower
      unless ["content-type", "content-transfer-encoding"].contains field do return ← emit "Comment" m.start m.stop
      let (blanks, start) := m.place 2
      emit "Name.Tag" m.start blanks
      emit "Text.Whitespace" blanks start
      goWithin start m.stop ["root", field] go
    | "get_body_tokens" => emitBody m
    | "store_content_type" =>
      let contentType ← m.text 1
      remember ({ · with contentType })
      let ((start, middle), (_, stop)) := (m.place 2, m.place 3)
      emit "Text.Whitespace" m.start start
      emit "Name.Label" start middle
      emit "Literal.String.Delimiter" middle (middle + 1)
      emit "Name.Label" (middle + 1) stop
    | "get_content_type_subtokens" =>
      emitGroups ["Text", "Text.Whitespace", "Name.Attribute", "Operator", "Literal.String"] m
      if (← m.text 3).toLower == "boundary" then
        let value := (← m.text 5).trimAscii
        let boundary := (((value.dropPrefix? "\"").bind (·.dropSuffix? "\"")).getD value).copy
        remember ({ · with boundary })
    | _ =>
      let encoding := (← m.text).toLower
      remember ({ · with encoding })
      emit "Name.Constant" m.start m.stop

end Pygments

import Latex.Languages
import Latex.Signature
import Web.Text

/-!
Colours source one line at a time, and tells what each part of it is for. What is still open at the end of a line, such as
math or a verbatim environment, carries over to the next as a `State`.
-/

namespace Web.Highlight

open Latex (Role Signature dictionary? signature)
open Text (byteAt scan between)

inductive Language where
  | tex
  | bib
  | plain
deriving BEq, DecidableEq, Repr, Inhabited

def Language.ofPath (path : String) : Language :=
  match (path.splitOn ".").getLast?.map String.toLower with
  | some "tex" | some "sty" | some "cls" | some "ltx" | some "def" | some "tikz" | some "clo" => .tex
  | some "bib" => .bib
  | _ => .plain

inductive Style where
  | text
  | command
  | keyword
  | environment
  | reference
  | math
  | delimiter
  | brace
  | symbol
  | comment
  | verbatim
  | heading
  /-- Words that somebody suggests to delete. They show in the text without being in it. -/
  | struck
deriving BEq, DecidableEq, Repr, Inhabited

/-- What else there is to know about an argument. -/
structure Argument where
  /-- Whether it is in brackets. -/
  isOption : Bool := false
  /-- The dictionary for the rest of it, if it has changed the language. -/
  language : Option String := none
  /-- The arguments that can come after it. -/
  next : Option Signature := none
deriving BEq, DecidableEq, Repr, Inhabited

inductive Context where
  /-- Math, and the text that ends it: a delimiter or the name of an environment. -/
  | math (closing : String)
  | verbatim (environment : String)
  /-- An argument, and how many braces inside it are open. -/
  | argument (role : Role) (depth : Nat) (argument : Argument := {})
  /-- An environment for something of its own, such as a table or a picture. -/
  | part (role : Role) (environment : String)
  /-- Everything before the text of a document. -/
  | preamble
  /-- Everything after it, which TeX does not read. -/
  | ended
  /-- Another language, by its dictionary, up to the end of an environment or to the next change. -/
  | language (dictionary : String) (environment : Option String)
deriving BEq, DecidableEq, Repr, Inhabited

/-- What is open, innermost first. -/
abbrev State := List Context

def roleOf : State → Role
  | [] => .text
  | .math _ :: _ => .math
  | .argument role .. :: _ | .part role _ :: _ => role
  | .language .. :: outer => roleOf outer
  | .verbatim _ :: _ => .code
  | .preamble :: _ | .ended :: _ => .setting

/-- The dictionary for what comes next, unless it is the one that the whole file has. -/
def languageOf : State → Option String
  | [] => none
  | .argument _ _ { language := some dictionary, .. } :: _ | .language dictionary _ :: _ => some dictionary
  | _ :: outer => languageOf outer

def _root_.Latex.Role.style : Role → Style
  | .heading => .heading
  | .reference => .reference
  | .math => .math
  | _ => .text

def styleOf (state : State) : Style :=
  match state with
  | .verbatim environment :: _ => if environment == "comment" then .comment else .verbatim
  | .ended :: _ => .comment
  | _ => (roleOf state).style

/-- Text up to the byte offset `stop`, starting where the token before it stops. -/
structure Token where
  style : Style
  stop : Nat
deriving BEq, Repr, Inhabited

def isMathEnvironment (name : String) : Bool := (Latex.environment name).body == .math

def isVerbatimEnvironment (name : String) : Bool := (Latex.environment name).body == .verbatim

/-- How deep a sectioning command is, from `\part` at 0. -/
def headingLevel (name : String) : Option Nat :=
  match name with
  | "part" => some 0
  | "chapter" => some 1
  | "section" => some 2
  | "subsection" => some 3
  | "subsubsection" => some 4
  | "paragraph" => some 5
  | "subparagraph" => some 6
  | _ => none

@[inline] def isLetter (byte : UInt8) : Bool :=
  (0x61 ≤ byte && byte ≤ 0x7A) || (0x41 ≤ byte && byte ≤ 0x5A) || byte == 0x40

@[inline] def isBlank (byte : UInt8) : Bool :=
  byte == 0x20 || byte == 0x09 || byte == 0x0D

def isBlankLine (text : String) : Bool :=
  scan text (!isBlank ·) 0 == text.utf8ByteSize

/-- Where `\end{environment}` starts, looking from `index` on. -/
partial def findEnd (text environment : String) (index : Nat) : Option Nat :=
  let index := scan text (· == 0x5C) index
  let closing := s!"\\end\{{environment}}"
  if index ≥ text.utf8ByteSize then none
  else if between text index (index + closing.utf8ByteSize) == closing then some index
  else findEnd text environment (index + 1)

/-- A name in braces after optional blanks, as the offsets of the opening brace and its closing one. -/
def bracedName (text : String) (index : Nat) : Option (Nat × Nat) :=
  let opening := scan text (!isBlank ·) index
  if byteAt text opening == 0x7B then
    let closing := scan text (· == 0x7D) opening
    if closing < text.utf8ByteSize then some (opening, closing) else none
  else
    none

/-- Bytes that end a run of ordinary text. -/
@[inline] def isSpecial (byte : UInt8) : Bool :=
  match byte with
  | 0x25 | 0x5C | 0x24 | 0x7B | 0x7D | 0x5B | 0x5D | 0x26 | 0x7E | 0x5E | 0x5F | 0x23 => true
  | _ => false

/-- Where something ends that belongs to a command without being one of its arguments: slides such as `<2->`, or before an
argument, places such as `(lr)`. -/
def closingMark (text : String) (first : UInt8) (index : Nat) : Option Nat :=
  let isInMark (byte : UInt8) : Bool := isLetter byte || 0x28 ≤ byte && byte ≤ 0x3A || byte == 0x7C || isBlank byte
  if first == 0x3C then
    let closing := scan text (!isInMark ·) (index + 1)
    if closing > index + 1 && byteAt text closing == 0x3E then some (closing + 1) else none
  else if first == 0x28 then
    let next := scan text (· == 0x29) index + 1
    if byteAt text next == 0x7B || byteAt text next == 0x5B || byteAt text next == 0x28 then some next else none
  else none

/-- Where a length ends that is written without braces, such as `-2mm` or `= 1em plus 2pt`. -/
def skipLength (text : String) (index : Nat) : Nat :=
  let start := scan text (fun byte => !isBlank byte && byte != 0x3D && byte != 0x2D && byte != 0x2B) index
  let stop := one start
  if stop == start then index else stretch "minus" (stretch "plus" stop)
where
  one (start : Nat) : Nat :=
    let digits := scan text (fun byte => (byte < 0x30 || 0x39 < byte) && byte != 0x2E && byte != 0x2C) start
    if digits == start then start else scan text (!isLetter ·) (scan text (!isBlank ·) digits)
  stretch (word : String) (index : Nat) : Nat :=
    let start := scan text (!isBlank ·) index
    let stop := start + word.utf8ByteSize
    if between text start stop == word then one (scan text (!isBlank ·) stop) else index

/-- What is open once the braces inside a formula are closed. -/
def leaveGroups (state : State) : State :=
  state.dropWhile fun
    | .argument .math .. => true
    | _ => false

/-- How many things that are open inside each other are told apart. Nobody writes that many, but reading must not get slower
and slower with every one that somebody has forgotten to close. -/
def deepest : Nat := 50

def isDeep (state : State) : Bool := !(state.drop deepest).isEmpty

/-- Opens something inside of what is open. -/
def enter (context : Context) (state : State) : State := if isDeep state then state else context :: state

/-- What is open after an opening brace, or a bracket around options. `pending` tells what the command before it takes. -/
def openArgument (pending : Signature) (isOption : Bool) (state : State) : State :=
  let (role, next) : Option Role × Signature :=
    if isOption then (pending.option, pending)
    else (pending.arguments.head?.join, { pending with arguments := pending.arguments.drop 1 })
  let around := roleOf state
  let role := role.getD (if around == .math then .text else around)
  let language := if isOption then none else pending.language
  enter (.argument role 0 { isOption, language, next := if next.arguments.isEmpty then none else some next }) state

def openBrace (pending : Option Signature) (state : State) : State :=
  match if isDeep state then none else pending, state with
  | some pending@{ arguments := _ :: _, .. }, _ => openArgument pending false state
  | _, .argument role depth argument :: outer => .argument role (depth + 1) argument :: outer
  | _, .math _ :: _ => enter (.argument .math 0) state
  | _, _ => state

/-- What stays open after a closing brace, and which arguments can come next. The brace also ends a formula or options left
open since its opening one. -/
def closeBrace : State → State × Option Signature
  | .argument _ 0 { isOption := true, .. } :: outer => closeBrace outer
  | .argument _ 0 { next, .. } :: outer => (outer, next)
  | .argument role (depth + 1) argument :: outer => (.argument role depth argument :: outer, none)
  | .math "$" :: .argument role depth argument :: outer => closeBrace (.argument role depth argument :: outer)
  | state => (state, none)

/-- What stays open after the end of an environment. -/
def leave (environment : String) (state : State) : State :=
  let isEnvironment : Context → Bool
    | .math name | .part _ name | .language _ (some name) => name == environment
    | _ => false
  match state.dropWhile (!isEnvironment ·) with
  | _ :: outer => outer
  | [] => state

/-- Goes on in another language up to the end of the argument, or else of the document. -/
def speak (dictionary : String) : State → State
  | .argument role depth argument :: outer => .argument role depth { argument with language := some dictionary } :: outer
  | .language _ none :: outer => .language dictionary none :: outer
  | state => enter (.language dictionary none) state

/-- What is open after an empty line, which ends what someone has forgotten to close. -/
def afterEmptyLine (state : State) : State :=
  if state.isEmpty then state
  else state.filter fun
    | .argument .. | .math _ => false
    | _ => true

variable {β : Type}

/-- Where reading goes on, and what it has found so far. -/
structure Cursor (β : Type) where
  index : Nat
  state : State
  /-- What can come next as the argument of a command. -/
  pending : Option Signature := none
  /-- What the part that was just read is for. -/
  role : Role := .setting
  out : β

/-- Reads the environment's name after a `\begin` or `\end` that stops at the byte offset `stop`. -/
@[inline] def readEnvironment (emit : β → Style → Nat → β) (text : String) (stop : Nat) (opens : Bool)
    (state : State) (out : β) : Cursor β :=
  let out := emit out .keyword stop
  match bracedName text stop with
  | none => { index := stop, state, out }
  | some (opening, closing) =>
    let name := between text (opening + 1) closing
    let out := emit out .brace (opening + 1)
    let out := if closing > opening + 1 then emit out .environment closing else out
    let out := emit out .brace (closing + 1)
    let index := closing + 1
    if !opens then { index, out, state := if name == "document" then [.ended] else leave name state }
    else if name == "document" then { index, out, state := state.filter (· matches .language ..) }
    else
      let { body, signature } := Latex.environment name
      match body with
      | .verbatim => { index, out, state := .verbatim name :: state }
      | .math => { index, out, state := enter (.math name) state, pending := some signature }
      | .part role =>
        -- An array inside a formula is a part of that.
        { index, out, state := if roleOf state == .math then state else enter (.part role name) state, pending := some signature }
      | .text =>
        let isOther := name == "otherlanguage" || name == "otherlanguage*"
        let language := if isOther then (bracedName text index).map fun (opening, closing) => between text (opening + 1) closing
          else (dictionary? name).map fun _ => name
        match language with
        | some language => {
            index, out, state := enter (.language ((dictionary? language).getD language) (some name)) state
            pending := if isOther then some { arguments := [some .setting] } else none }
        | none => { index, out, state, pending := some signature }

/-- Reads the command whose backslash is at `index`. After a command that takes arguments, it can be the first of them. -/
@[inline] def readCommand (emit : β → Style → Nat → β) (text : String) (index : Nat) (state : State)
    (pending : Option Signature) (out : β) : Cursor β :=
  let size := text.utf8ByteSize
  let start := index + 1
  let letters := scan text (!isLetter ·) start
  if letters == start then
    let stop := min size (start + max 1 (String.Pos.Raw.get text ⟨start⟩).utf8Size)
    let (style, state) : Style × State := match byteAt text start with
      | 0x5B => (.delimiter, enter (.math "\\]") state)
      | 0x28 => (.delimiter, enter (.math "\\)") state)
      | 0x5D | 0x29 => match leaveGroups state with
        | .math _ :: outer => (.delimiter, outer)
        | _ => (.command, state)
      | _ => (.command, state)
    { index := stop, state, pending := if byteAt text start == 0x5C then some {} else none, out := emit out style stop }
  else
    let name := between text start letters
    let stop := if byteAt text letters == 0x2A then letters + 1 else letters
    if name == "begin" || name == "end" then
      readEnvironment emit text letters (name == "begin") state out
    else if name == "verb" || name == "lstinline" then
      let mark := byteAt text stop
      let closing := scan text (· == if mark == 0x7B then 0x7D else mark) (stop + 1)
      let after := min size (closing + 1)
      { index := after, state, role := .code, out := emit (emit out .command stop) .verbatim after }
    else
      let out := emit out (if Latex.isKeyword name then .keyword else .command) stop
      match pending with
      | some pending@{ arguments := _ :: next :: rest, .. } =>
        { index := stop, state, pending := some { pending with arguments := next :: rest }, out }
      | _ =>
        let language := if name == "selectlanguage" || name == "foreignlanguage" then bracedName text stop else none
        match language with
        | some (opening, closing) =>
          let language := between text (opening + 1) closing
          let dictionary := (dictionary? language).getD language
          let out := emit (emit (emit out .brace (opening + 1)) .text closing) .brace (closing + 1)
          if name == "selectlanguage" then { index := closing + 1, state := speak dictionary state, out }
          else { index := closing + 1, state, pending := some { arguments := [none], language := some dictionary }, out }
        | none =>
          let state := if name == "documentclass" || name == "usepackage" || name == "RequirePackage" then
              if state.contains .preamble then state else .preamble :: state
            else state
          let signature := signature name
          if signature.takesLength then
            let after := skipLength text stop
            { index := after, state, out := if after > stop then emit out (styleOf state) after else out }
          else { index := stop, state, pending := some signature, out }

/-- Reads what starts at the byte offset `index`, which is inside the line. -/
@[inline] def readToken (emit : β → Style → Nat → β) (text : String) (index : Nat) (state : State)
    (pending : Option Signature) (out : β) : Cursor β :=
  let size := text.utf8ByteSize
  match state with
  | .ended :: _ => { index := size, state, out := emit out .comment size }
  | .verbatim environment :: outer =>
    match findEnd text environment index with
    | some stop =>
      let out := if stop > index then emit out (styleOf state) stop else out
      let name := stop + 5
      let closing := name + environment.utf8ByteSize
      let out := emit out .keyword (stop + 4)
      let out := emit out .brace name
      let out := emit out .environment closing
      { index := closing + 1, state := outer, out := emit out .brace (closing + 1) }
    | none => { index := size, state, out := emit out (styleOf state) size }
  | _ =>
    match byteAt text index with
    | 0x25 => { index := size, state, out := emit out .comment size }
    | 0x5C => readCommand emit text index state pending out
    | 0x24 =>
      let isDouble := byteAt text (index + 1) == 0x24
      let (length, state) : Nat × State := match leaveGroups state, isDouble with
        | .math "$" :: outer, _ => (1, outer)
        | .math "$$" :: outer, true => (2, outer)
        | _, true => (2, enter (.math "$$") state)
        | _, false => (1, enter (.math "$") state)
      { index := index + length, state, out := emit out .delimiter (index + length) }
    | 0x7B => { index := index + 1, state := openBrace pending state, out := emit out .brace (index + 1) }
    | 0x7D =>
      let (state, pending) := closeBrace state
      { index := index + 1, state, pending, out := emit out .brace (index + 1) }
    | 0x5B =>
      let state := match pending with
        | some pending => if roleOf state == .math then state else openArgument pending true state
        | none => state
      { index := index + 1, state, out := emit out .brace (index + 1) }
    | 0x5D =>
      let (state, pending) := match state with
        | .argument _ 0 { isOption := true, next, .. } :: outer => (outer, next)
        | _ => (state, none)
      { index := index + 1, state, pending, out := emit out .brace (index + 1) }
    | 0x23 =>
      let next := byteAt text (index + 1)
      let stop := if 0x30 ≤ next && next ≤ 0x39 then index + 2 else index + 1
      { index := stop, state, pending, out := emit out .symbol stop }
    | 0x26 | 0x7E | 0x5E | 0x5F =>
      { index := index + 1, state, out := emit out .symbol (index + 1) }
    | first =>
      match if pending.isSome && roleOf state != .math then closingMark text first index else none with
      | some stop => { index := stop, state, pending, out := emit out (styleOf state) stop }
      | none =>
        let stop := scan text isSpecial index
        let pending := if pending.isSome && scan text (!isBlank ·) index ≥ stop then pending else none
        { index := stop, state, pending, role := roleOf state, out := emit out (styleOf state) stop }

/--
Reads TeX from the byte offset `index` to the end of the line. `emit out style stop` adds a token.

This is the only function here that calls itself for each token, because only such calls become a loop
in WebAssembly.
-/
@[specialize] partial def readTex (emit : β → Style → Nat → β) (text : String) (index : Nat)
    (state : State) (pending : Option Signature) (out : β) : β × State :=
  if index ≥ text.utf8ByteSize then
    (out, state)
  else
    let { index, state, pending, out, .. } := readToken emit text index state pending out
    readTex emit text index state pending out

/-- Reads a line of a BibTeX file, where nothing carries over. -/
@[specialize] def readBib (emit : β → Style → Nat → β) (text : String) (out : β) : β :=
  let size := text.utf8ByteSize
  let start := scan text (!isBlank ·) 0
  if start ≥ size then out
  else match byteAt text start with
    | 0x25 => emit out .comment size
    | 0x40 =>
      let opening := scan text (· == 0x7B) start
      if opening < size then
        let key := scan text (· == 0x2C) opening
        let out := emit (emit out .keyword opening) .brace (opening + 1)
        let out := emit out .reference key
        if key < size then emit out .symbol size else out
      else
        emit out .keyword size
    | _ =>
      let equals := scan text (· == 0x3D) start
      if equals < size && scan text (fun byte => byte == 0x7B || byte == 0x22) start > equals then
        let out := emit (emit out .command equals) .symbol (equals + 1)
        if equals + 1 < size then emit out .text size else out
      else
        emit out .text size

@[specialize] def read (language : Language) (emit : β → Style → Nat → β) (text : String)
    (state : State) (out : β) : β × State :=
  match language with
  | .tex =>
    if isBlankLine text then
      let out := if text.isEmpty then out else emit out (styleOf state) text.utf8ByteSize
      match state with
      | .verbatim _ :: _ => (out, state)
      | _ => (out, afterEmptyLine state)
    else
      readTex emit text 0 state none out
  | .bib => (readBib emit text out, [])
  | .plain => (if text.isEmpty then out else emit out .text text.utf8ByteSize, [])

/-- The tokens of a line, which cover it completely. Neighbours of the same style are joined. -/
def tokens (language : Language) (text : String) (state : State) : Array Token :=
  (read language add text state #[]).1
where
  add (out : Array Token) (style : Style) (stop : Nat) : Array Token :=
    match out.back? with
    | some last => if last.style == style then out.pop.push { style, stop } else out.push { style, stop }
    | none => out.push { style, stop }

/-- What is open after a line that starts in `state`. -/
def after (language : Language) (text : String) (state : State) : State :=
  (read language (fun out _ _ => out) text state ()).2

/-- A line of the outline. -/
structure Heading where
  /-- How deep a section is, from `\part` at 0. A slide has no such level, since it goes below whatever section it is in. -/
  level : Option Nat
  title : String
deriving BEq, Repr, Inhabited

/-- What a line starts with that belongs in the outline: a sectioning command, or the title of a slide. -/
def heading (text : String) : Option Heading := do
  let start := scan text (!isBlank ·) 0
  guard (byteAt text start == 0x5C)
  let letters := scan text (!isLetter ·) (start + 1)
  match between text (start + 1) letters with
  | "begin" =>
    guard (Text.isAt text "{frame}" letters)
    let index := Nat.repeat skipOption 3 (letters + "{frame}".utf8ByteSize)
    if byteAt text index == 0x7B then titled none text index else frameTitle? index
  | "frame" | "frametitle" => frameTitle? start
  | command => titled (← headingLevel command) text letters
where
  /-- Skips one of the things that can come before the title of a frame, such as `<beamer>` or `[fragile]`. -/
  skipOption (index : Nat) : Nat :=
    let index := scan text (!isBlank ·) index
    match byteAt text index with
    | 0x3C => scan text (· == 0x3E) index + 1
    | 0x5B => scan text (· == 0x5D) index + 1
    | _ => index
  frameTitle? (index : Nat) : Option Heading := do
    let _ :: rest :: _ := (between text index text.utf8ByteSize).splitOn "\\frametitle" | none
    titled none rest 0
  /-- What is in the first braces from `index` on, if there is anything. -/
  titled (level : Option Nat) (text : String) (index : Nat) : Option Heading := do
    let opening := scan text (· == 0x7B) index
    let title := between text (opening + 1) (closing text (opening + 1) 0)
    guard (!isBlankLine title)
    return { level, title }
  closing (text : String) (index depth : Nat) : Nat :=
    if inside : index < text.utf8ByteSize then
      match text.getUTF8Byte ⟨index⟩ inside with
      | 0x7B => closing text (index + 1) (depth + 1)
      | 0x7D => if depth = 0 then index else closing text (index + 1) (depth - 1)
      | _ => closing text (index + 1) depth
    else
      text.utf8ByteSize
  termination_by text.utf8ByteSize - index

end Web.Highlight

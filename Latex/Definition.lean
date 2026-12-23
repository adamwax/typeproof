import Collab.Index
import Latex.Argument

/-! Finds the commands and environments that a source file defines. -/

namespace Latex

open Argument
open Collab (Meaning)
open Web.Text (byteAt between)

/-- What one command of a source file defines. -/
structure Definition where
  /-- With the arguments as they are typed, such as `\norm[]{}` and `\begin{remark}{}`. -/
  names : List String
  /-- What the command stands for, if the definition says it in so many words. -/
  meaning : Option Meaning := none
  /-- Where what follows the definition starts. -/
  next : Nat

namespace Definition

private def braces (count : Nat) : String := String.join (List.replicate (min count 9) "{}")

/-- The arguments of a command or an environment. -/
private structure Parameters where
  /-- As they are typed. -/
  typed : String := ""
  count : Nat := 0
  /-- What the first one is if it is left out. -/
  default : Option String := none
  /-- Where the definition goes on after them. -/
  next : Nat

/-- Reads arguments that are given as a number, such as `[2]`, and perhaps a default for the first, such as `[2][x]`. -/
private def counted (text : String) (index : Nat) : Parameters :=
  match brackets? text index with
  | none => { next := index }
  | some number =>
    let count := (number.of text).trimAscii.toNat?.getD 0
    match brackets? text number.next with
    | some default => { typed := "[]" ++ braces (count - 1), count, default := default.of text, next := default.next }
    | none => { typed := braces count, count, next := number.next }

/-- Reads the parameters of a `\def`, such as `#1#2`. -/
private def numbered (text : String) (index : Nat) : Parameters :=
  let count := ((List.range 9).takeWhile fun number =>
    between text (index + 2 * number) (index + 2 * number + 2) == s!"#{number + 1}").length
  { typed := braces count, count, next := index + 2 * count }

private def dropGroup (specification : List Char) : List Char :=
  match specification.dropWhile (· == ' ') with
  | '{' :: rest => go rest 0
  | rest => rest
where
  go : List Char → Nat → List Char
    | '{' :: rest, depth => go rest (depth + 1)
    | '}' :: rest, 0 => rest
    | '}' :: rest, depth + 1 => go rest depth
    | _ :: rest, depth => go rest depth
    | [], _ => []

/-- The arguments that `\NewDocumentCommand` specifies, such as `*[]{}` for `s o m`. -/
private partial def specified : List Char → String
  | 'm' :: rest | 'v' :: rest => "{}" ++ specified rest
  | 's' :: rest => "*" ++ specified rest
  | 'o' :: rest => "[]" ++ specified rest
  | 'O' :: rest => "[]" ++ specified (dropGroup rest)
  | 't' :: _ :: rest | 'd' :: _ :: _ :: rest => specified rest
  | 'D' :: _ :: _ :: rest | 'e' :: rest | '>' :: rest => specified (dropGroup rest)
  | 'E' :: rest => specified (dropGroup (dropGroup rest))
  | ' ' :: rest | '\n' :: rest | '+' :: rest | '!' :: rest => specified rest
  | _ => ""

private def environment (name arguments : String) : String := s!"\\begin\{{name}}{arguments}"

/-- What a definition says in which the arguments and the body come after `command`. -/
private def defining (text : String) (command : Argument) (parameters : Parameters) (hasMeaning : Bool := true) : Definition :=
  let { typed, count, default, next } := parameters
  let name := command.of text
  match braces? text next with
  | some body => {
      names := [name ++ typed]
      meaning := if hasMeaning then some { name, parameters := count, default, body := body.of text } else none
      next := body.next }
  | none => { names := [name ++ typed], next }

/-- What the command `definer` defines, whose arguments start at `index`. -/
def read? (text definer : String) (index : Nat) : Option Definition := do
  let index := skipStar text index
  match definer with
  | "newcommand" | "renewcommand" | "providecommand" | "DeclareRobustCommand" =>
    let command ← command? text index
    return defining text command (counted text command.next)
  | "def" | "gdef" | "edef" | "xdef" =>
    let command ← command? text index
    return defining text command (numbered text command.next)
  | "NewDocumentCommand" | "RenewDocumentCommand" | "ProvideDocumentCommand" | "DeclareDocumentCommand" =>
    let command ← command? text index
    let arguments ← braces? text command.next
    let specification := (arguments.of text).toList
    -- Without optional ones, which would have to be looked for in what someone writes.
    let isPlain := specification.all fun c => c == 'm' || c == '+' || c.isWhitespace
    return defining text command (hasMeaning := isPlain)
      { typed := specified specification, count := specification.count 'm', next := arguments.next }
  | "newenvironment" | "renewenvironment" =>
    let name ← braces? text index
    let { typed, next, .. } := counted text name.next
    return { names := [environment (name.of text) typed], next := skipBraces text next 2 }
  | "NewDocumentEnvironment" | "RenewDocumentEnvironment" | "ProvideDocumentEnvironment" | "DeclareDocumentEnvironment" =>
    let name ← braces? text index
    let arguments ← braces? text name.next
    return {
      names := [environment (name.of text) (specified (arguments.of text).toList)]
      next := skipBraces text arguments.next 2 }
  | "newtheorem" | "declaretheorem" =>
    let name ← braces? text (skipBrackets text index)
    return { names := [environment (name.of text) "[]"], next := skipBraces text (skipBrackets text name.next) 1 }
  | "DeclareMathOperator" =>
    let command ← command? text index
    let definition := defining text command { next := command.next }
    return { definition with meaning := definition.meaning.map fun meaning =>
      { meaning with body := s!"\\operatorname\{{meaning.body}}" } }
  | "DeclarePairedDelimiter" =>
    let command ← command? text index
    return { names := [command.of text ++ "*[]{}"], next := skipBraces text command.next 2 }
  | "newif" =>
    let command ← command? text index
    let condition := (between text (command.start + 3) command.stop)
    return { names := [command.of text, s!"\\{condition}true", s!"\\{condition}false"], next := command.next }
  | "let" =>
    let command ← command? text index
    let name := command.of text
    let other := command? text (if byteAt text command.next == 0x3D then command.next + 1 else command.next)
    return {
      names := [name]
      meaning := other.map fun other => { name, parameters := 0, default := none, body := other.of text }
      next := command.next }
  | "newlength" | "newsavebox" =>
    let command ← command? text index
    return { names := [command.of text], next := command.next }
  | _ => none

end Definition

end Latex

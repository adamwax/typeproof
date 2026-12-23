import Latex.Definition
import Latex.Readable

/-! Commands that people have defined themselves, and what readers see of them. -/

namespace Latex

open Argument
open Collab (Meaning)
open Web.Highlight (isLetter)
open Web.Text (byteAt scan between)

/-- What each command stands for that people here have defined. -/
abbrev Meanings := Std.HashMap String Meaning

namespace Meaning

/-- The argument that comes next, with or without braces, and where it ends. -/
private def argument (text : String) (index : Nat) : String × Nat :=
  match braces? text index with
  | some argument => (argument.of text, argument.next)
  | none =>
    let start := skipBlanks text index
    let stop := (command? text start).elim (start + (String.Pos.Raw.get text ⟨start⟩).utf8Size) (·.next)
    (between text start stop, min stop text.utf8ByteSize)

/-- Two pieces of source one after the other. The name of a command at the end of the first does not go on in the second. -/
private def joined (first second : String) : String :=
  let length := (first.takeEndWhile Char.isAlpha).utf8ByteSize
  let isCommand := 0 < length && byteAt first (first.utf8ByteSize - length - 1) == 0x5C
  if isCommand && second.startsWith Char.isAlpha then first ++ " " ++ second else first ++ second

/-- The body with arguments in the place of `#1` and so on. -/
private def filled (meaning : Meaning) (arguments : Array String) : String :=
  match meaning.body.splitOn "#" with
  | [] => ""
  | first :: rest => rest.foldl (init := first) fun out piece =>
    let digit := piece.front
    if '1' ≤ digit && digit ≤ '9' then
      joined (joined out (arguments.getD (digit.toNat - '1'.toNat) "")) (piece.drop 1).copy
    else out ++ "#" ++ piece

/-- The arguments of a command that start at `index`, and where they end. -/
private def arguments (meaning : Meaning) (text : String) (index : Nat) : Array String × Nat :=
  let (arguments, count, index) := match meaning.default, meaning.parameters with
    | some default, count + 1 => match brackets? text index with
      | some option => (#[option.of text], count, option.next)
      | none => (#[default], count, index)
    | _, count => (#[], count, index)
  let (arguments, next) := count.fold (init := (arguments, index)) fun _ _ (arguments, index) =>
    let (argument, next) := argument text index
    (arguments.push argument, next)
  -- TeX drops blanks after the name of a command. Those who want to keep them use `\xspace`, and operators have room around them.
  let keepsBlanks := meaning.body.contains "\\xspace" || meaning.body.startsWith "\\operatorname"
  (arguments, if meaning.parameters = 0 && !keepsBlanks then scan text (0x20 < ·) next else next)

end Meaning

/-- How many commands are replaced in a title at most, because each can stand for several others. -/
private def mostReplaced : Nat := 100

/-- A source with what they stand for in the place of the commands that people here have defined. -/
partial def expand (meanings : Meanings) (source : String) : String :=
  if meanings.isEmpty then source else (go source [] mostReplaced "").1
where
  /-- Adds a source to `out`, and returns how many commands can still be replaced after that. The commands in `inside` are being
  replaced already, and stay as they are. -/
  go (source : String) (inside : List String) (left : Nat) (out : String) : String × Nat :=
    let start := scan source (· == 0x5C) 0
    if left = 0 || source.utf8ByteSize ≤ start then (Meaning.joined out source, left)
    else
      let letters := scan source (!isLetter ·) (start + 1)
      let stop := max letters (min source.utf8ByteSize (start + 1 + (String.Pos.Raw.get source ⟨start + 1⟩).utf8Size))
      let name := between source start stop
      let after (index : Nat) : String := between source index source.utf8ByteSize
      match if inside.contains name then none else meanings[name]? with
      | some meaning =>
        let (arguments, next) := Meaning.arguments meaning source stop
        let (arguments, left) := arguments.foldl (init := (#[], left - 1)) fun (arguments, left) argument =>
          let (argument, left) := go argument inside left ""
          (arguments.push argument, left)
        let (out, left) := go (Meaning.filled meaning arguments) (name :: inside) left (Meaning.joined out (between source 0 start))
        go (after next) inside left out
      | none => go (after stop) inside left (Meaning.joined out (between source 0 stop))

/-- What readers see of a title or of anything else that is short, as far as that can be told without TeX. -/
def readableWith (meanings : Meanings) (source : String) : String :=
  readable (if source.contains '\\' then expand meanings source else source)

end Latex

import Pygments.Token
import Pygments.Regex.Machine

/-! # Filters: what can happen to tokens before they are written -/

namespace Pygments

/-- Goes over tokens one after the other. -/
abbrev Filter := Array Token → Array Token

namespace Filter

/-- Makes one token of those that follow each other and have the same type. -/
def merge : Filter := fun tokens =>
  let (done, last?) := tokens.foldl (init := (#[], none)) fun (done, last?) (token : Token) =>
    match last? with
    | some last => if last.type == token.type then (done, some { last with text := last.text ++ token.text }) else (done.push last, some token)
    | none => (done, some token)
  done ++ last?.toArray

inductive Case where
  | lower | upper | capitalized

/-- Writes keywords in another case. -/
def keywordCase (case : Case) : Filter := fun tokens =>
  let convert (text : String) := match case with
    | .lower => text.toLower
    | .upper => text.toUpper
    | .capitalized => text.toLower.capitalize
  tokens.map fun token => if token.type.isIn "Keyword" then { token with text := convert token.text } else token

/-- Drops so many characters from the start of each line. -/
def gobble (count : Nat) : Filter := fun tokens =>
  let (tokens, _) := tokens.foldl (init := (#[], count)) fun (done, left) (token : Token) =>
    let (lines, left) := (token.text.splitOn "\n").foldl (init := (#[], left)) fun (lines, left) line =>
      -- All lines after the first one of this token start here.
      let left := if lines.isEmpty then left else count
      (lines.push (line.drop left).copy, left - line.length)
    let text := "\n".intercalate lines.toList
    (if text.isEmpty then done else done.push { token with text }, left)
  tokens

/-- Marks some words in comments and in documentation. -/
def codeTags (words : List String) : Filter := fun tokens =>
  let isWordCharacter (c? : Option Char) := c?.any CharSet.word.contains
  let isMarked (type : TokenType) := type.isIn "Literal.String.Doc" || type.isIn "Comment" && !type.isIn "Comment.Preproc"
  let rec mark (type : TokenType) (before : List Char) (last? : Option Char) (rest : List Char) (fuel : Nat) (done : Array Token) :
      Array Token :=
    let plain (done : Array Token) := if before.isEmpty then done else done.push { start := 0, type, text := .ofList before.reverse }
    match fuel, rest with
    | 0, _ | _, [] => plain done
    | fuel + 1, c :: tail =>
      let found? := words.find? fun word =>
        let after := rest.drop word.length
        word.toList.isPrefixOf rest && isWordCharacter last? != isWordCharacter c
          && isWordCharacter word.toList.getLast? != isWordCharacter after.head?
      match found? with
      | some word =>
        mark type [] word.toList.getLast? (rest.drop word.length) fuel ((plain done).push { start := 0, type := "Comment.Special", text := word })
      | none => mark type (c :: before) (some c) tail fuel done
  tokens.foldl (init := #[]) fun done token =>
    if isMarked token.type then mark token.type [] none token.text.toList (token.text.length + 1) done else done.push token

end Filter

end Pygments

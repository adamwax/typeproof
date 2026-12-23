import Std.Data.HashMap

/-! # Tokens: pieces of code of which a lexer has found out what they are -/

namespace Pygments

/-- What a piece of code is, such as `Name.Builtin`. A name also stands for all those that go on with a dot. The name `Token`
stands for everything. -/
structure TokenType where
  name : String
deriving BEq, Hashable, Inhabited

namespace TokenType

instance : Coe String TokenType := ⟨mk⟩

/-- Whether a type is another one or a special case of it. -/
def isIn (type general : TokenType) : Bool :=
  type == general || general.name == "Token" || type.name.startsWith (general.name ++ ".")

/-- A type and all that it is a special case of, the most general one first. `Token` is not among them. -/
def ancestors (type : TokenType) : List TokenType :=
  if type.name == "Token" then [] else
  let (_, types) := (type.name.splitOn ".").foldl (init := ("", [])) fun (path, types) part =>
    let path := if path.isEmpty then part else s!"{path}.{part}"
    (path, ⟨path⟩ :: types)
  types.reverse

end TokenType

structure Token where
  /-- Where it starts in the text, in bytes. -/
  start : Nat
  type : TokenType
  text : String
deriving Inhabited

/-- The same piece of code as something else. -/
def Token.as (token : Token) (type : TokenType) : Token := { token with type }

/-- Puts tokens between others. Each of the insertions has a place in the text that the others make up. What a token has
before and after that place becomes two tokens. -/
def insertInto (tokens : Array Token) (insertions : Array (Nat × Array Token)) : Array Token := Id.run do
  let insertions := insertions.filter (!·.2.isEmpty)
  let some first := insertions[0]? | return tokens
  let mut result := Array.emptyWithCapacity (tokens.size + 2 * insertions.size)
  let mut start := (tokens[0]?.map (·.start)).getD 0
  let mut next? := some first
  let mut index := 0
  for token in tokens do
    let mut done := 0
    while next?.any fun (place, _) => place <= token.start + token.text.utf8ByteSize do
      let some (place, inserted) := next? | break
      if token.start + done < place then
        let text := String.Pos.Raw.extract token.text ⟨done⟩ ⟨place - token.start⟩
        result := result.push { token with start, text }
        start := start + text.utf8ByteSize
      for token in inserted do
        result := result.push { token with start }
        start := start + token.text.utf8ByteSize
      done := place - token.start
      index := index + 1
      next? := insertions[index]?
    if done < token.text.utf8ByteSize then
      let text := if done == 0 then token.text else String.Pos.Raw.extract token.text ⟨done⟩ token.text.rawEndPos
      result := result.push { token with start, text }
      start := start + text.utf8ByteSize
  for (_, inserted) in insertions.toSubarray index do
    for token in inserted do
      result := result.push { token with start }
      start := start + token.text.utf8ByteSize
  return result

end Pygments

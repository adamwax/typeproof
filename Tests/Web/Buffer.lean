import Tests.Web.Check
import Web.Buffer

namespace WebTests

open Web

def alphabet : Array String :=
  #["a", "b", " ", "\n", "\n", "é", "漢", "🙂", "\\", "xyz", "one two\nthree", "\n\n"]

def randomText (pieces : Nat) : Check String := do
  let mut text := ""
  for _ in [0:pieces] do
    text := text ++ (← pick alphabet)
  return text

def lines (text : String) : Array String :=
  (text.splitOn "\n").toArray

def spliced (text : String) (start stop : Nat) (inserted : String) : String :=
  String.ofList (text.toList.take start ++ inserted.toList ++ text.toList.drop stop)

def startOf (text : String) (line : Nat) : Nat :=
  ((lines text).extract 0 line).foldl (fun total line => total + line.length + 1) 0

def agrees (name : String) (buffer : Buffer) (text : String) : Check Unit := do
  expect s!"{name}: text" buffer.toString text
  expect s!"{name}: length" buffer.length text.length
  let expected := lines text
  expect s!"{name}: line count" buffer.lineCount expected.size
  for line in [0:expected.size] do
    expect s!"{name}: line {line}" (buffer.line line) expected[line]!
    expect s!"{name}: start of line {line}" (buffer.lineStart line) (startOf text line)
  for _ in [0:4] do
    let position ← random 0 text.length
    let before := (text.toList.take position).count '\n'
    expect s!"{name}: line at {position}" (buffer.lineAt position) before
    let stop ← random position text.length
    expect s!"{name}: slice {position} to {stop}" (buffer.slice position stop)
      (String.ofList ((text.toList.drop position).take (stop - position)))

def bufferTests : Check Unit := do
  agrees "empty" .empty ""
  agrees "one newline" (.ofString "\n") "\n"
  for round in [0:40] do
    let mut text ← randomText (← random 0 1500)
    let mut buffer := Buffer.ofString text
    agrees s!"built {round}" buffer text
    for edit in [0:25] do
      let start ← random 0 text.length
      let stop ← random start (min text.length (start + (← pick #[0, 0, 3, 40, 2000])))
      let inserted ← randomText (← pick #[0, 1, 1, 5, 900])
      text := spliced text start stop inserted
      buffer := buffer.replace start stop inserted
      expect s!"edited {round}.{edit}" buffer.toString text
    agrees s!"after edits {round}" buffer text

  expect "apply" ((Buffer.ofString "hello world").apply
    [.retain 5, .insert ",", .retain 1, .delete 5, .insert "Lean"] |>.map (·.toString)) (some "hello, Lean")
  expect "apply past the end" ((Buffer.ofString "abc").apply [.retain 4] |>.map (·.toString)) none

def paragraph : String :=
  "The \\emph{quick} brown fox jumps over $x^2 + y^2 = z^2$ lazy dogs, as \\cite{knuth84} shows.\n"

def bufferTimings : Check Unit := do
  let copies ← random (1024 * 1024 / paragraph.length) (1024 * 1024 / paragraph.length)
  let text := String.join (List.replicate copies paragraph)
  IO.println s!"Buffer of {text.length} characters"
  let built : Buffer ← timed "build" 1 fun _ => do
    let built := Buffer.ofString text
    IO.println s!"  {built.lineCount} lines"
    return built
  let positions ← (List.range 10000).mapM fun _ => random 0 text.length
  let buffer : Buffer ← timed "type one character" 10000 fun _ => do
    let mut buffer := built
    for position in positions do
      buffer := buffer.replace position position "x"
    IO.println s!"  {buffer.length} characters, height {buffer.chunks.height}"
    return buffer
  let total : Nat ← timed "read one line" 10000 fun _ => do
    let mut total := 0
    for position in positions do
      total := total + (buffer.line (buffer.lineAt position)).length
    return total
  IO.println s!"  {total} characters read"

end WebTests

import Pdf.Inflate
import Pdf.Deflate
import Tests.PdfSupport

/-! Streams pass between our Flate and the zlib inside Node, in both directions. -/

open Pdf Tests

def text (words : Nat) : ByteArray := Id.run do
  let vocabulary := #["the", "of", "BT", "/F1", "9.9626", "Tf", "[(Hello)-333(world)]TJ", "ET\n", "0"]
  let picks := noise 7 words
  let mut out := ByteArray.empty
  for pick in picks do
    out := out ++ vocabulary[pick.toNat % vocabulary.size]!.toUTF8 ++ " ".toUTF8
  return out

def repeated (block : ByteArray) (times : Nat) : ByteArray :=
  times.fold (init := .empty) fun _ _ out => out ++ block

def samples : Array (String × ByteArray) := #[
  ("nothing", .empty),
  ("one byte", ⟨#[42]⟩),
  ("two bytes", ⟨#[42, 42]⟩),
  ("a long run", ⟨.replicate 100000 97⟩),
  ("every byte", repeated ⟨.ofFn (n := 256) fun i => i.val.toUInt8⟩ 40),
  ("noise", noise 1 100000),
  ("a stored block's limit", noise 2 65535),
  ("one past a stored block's limit", noise 3 65536),
  ("copies from as far back as they go", repeated (noise 4 32768) 3),
  ("repeats too far back to copy", repeated (noise 5 32769) 3),
  ("few symbols", ⟨(noise 6 50000).data.map (· &&& 3)⟩),
  ("a run of many windows", ⟨.replicate 20000000 97⟩),
  ("runs between noise", (List.range 8).foldl (init := .empty) fun out seed => out ++ noise (seed + 7) 50000 ++ ⟨.replicate 700000 98⟩),
  ("text", text 400000)]

def unzip (stream : ByteArray) : Except String ByteArray :=
  let progress := Flate.inflateFrom stream 2
  progress.result.map fun _ => progress.out

/-- The same data as one stream, from parts of these sizes and the rest. -/
def compressParts (data : ByteArray) (sizes : List Nat) : ByteArray :=
  let rec go (compressor : Compressor) (start : Nat) : List Nat → ByteArray
    | [] => (compressor.add (data.extract start data.size) true).finish
    | size :: sizes => go (compressor.add (data.extract start (start + size)) false) (start + size) sizes
  go (.ofSize data.size) 0 sizes

def nodeInflate : String :=
  "const f=require('fs'),z=require('zlib');for(const n of f.readdirSync('.'))if(n.endsWith('.ours'))\
   f.writeFileSync(n+'.raw',z.inflateSync(f.readFileSync(n)))"

/-- Every level, and the strategies that force fixed codes, no copies, and only runs. The checksum, too. -/
def nodeDeflate : String :=
  "const f=require('fs'),z=require('zlib'),c=z.constants;for(const n of f.readdirSync('.'))\
   if(n.endsWith('.data')){const d=f.readFileSync(n);f.writeFileSync(n+'.crc',String(z.crc32(d)));\
   for(let l=0;l<10;l++)f.writeFileSync(n+'.level'+l,z.deflateSync(d,{level:l}));\
   for(const s of [c.Z_FIXED,c.Z_HUFFMAN_ONLY,c.Z_RLE])f.writeFileSync(n+'.strategy'+s,z.deflateSync(d,{strategy:s}))}"

def tests : TestM Unit := do
  IO.FS.withTempDir fun directory => do
    let mut theirs := 0
    let mut ours := 0
    for h : i in [0:samples.size] do
      let (name, data) := samples[i]
      let stream := compress data
      check s!"{name}: we read back what we wrote" ((unzip stream).toOption == some data)
      for sizes in [[0], [1, 1], [600, 0, 30000], [70000, 5], .replicate 9 20000] do
        check s!"{name}: parts of {sizes} give the same stream" (compressParts data sizes == stream)
      let limited (most : Nat) := Flate.inflateFrom stream 2 most
      check s!"{name}: a limit of just its size is no trouble" <|
        (limited data.size).result.isOk && (limited data.size).out == data
      if data.size > 0 then
        let { out, result } := limited (data.size / 2)
        check s!"{name}: decoding stops soon after half of it" <|
          !result.isOk && out.size ≤ data.size / 2 + 65535 && out == data.extract 0 out.size
      IO.FS.writeBinFile (directory / s!"{i}.data") data
      IO.FS.writeBinFile (directory / s!"{i}.ours") stream
      ours := ours + stream.size
    discard <| run "node" #["-e", nodeInflate] directory
    discard <| run "node" #["-e", nodeDeflate] directory
    for h : i in [0:samples.size] do
      let (name, data) := samples[i]
      let back ← IO.FS.readBinFile (directory / s!"{i}.ours.raw")
      check s!"{name}: Node inflates our stream" (back == data)
      check s!"{name}: the same CRC-32 as Node's" <|
        toString (crc32 data) == (← IO.FS.readFile (directory / s!"{i}.data.crc"))
      theirs := theirs + (← IO.FS.readBinFile (directory / s!"{i}.data.level6")).size
      for suffix in (List.range 10).map (s!"level{·}") ++ ["strategy4", "strategy2", "strategy3"] do
        let stream ← IO.FS.readBinFile (directory / s!"{i}.data.{suffix}")
        match unzip stream with
        | .ok out => check s!"{name}: we inflate Node's {suffix}" (out == data)
        | .error message => check s!"{name}: we inflate Node's {suffix}" false message
    IO.println s!"compressed size of all samples: ours {ours}, zlib level 6 {theirs}"
  let stream := compress (text 1000)
  for cut in [0, 1, 7, 100, stream.size - 5] do
    let progress := Flate.inflateFrom (stream.extract 0 cut) 2
    check s!"a stream cut at {cut} is an error" !progress.result.isOk
    check s!"a stream cut at {cut} still gives a prefix"
      (progress.out == (text 1000).extract 0 progress.out.size)

def main : IO UInt32 := runTests tests

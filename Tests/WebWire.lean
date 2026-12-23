import Web.Command

open Web

def pointer : Pointer :=
  { id := -1, x := 12.5, y := -3, offsetX := 0.25, offsetY := 1e300, button := 2, buttons := 4,
    clicks := 3, modifiers := { shift := true, command := true } }

def box : Box := { x := -0.5, y := 1, width := 640, height := 480.75 }

def view : View :=
  { left := 1, top := 2, width := 3, height := 4, contentWidth := 5, contentHeight := 6 }

def file : File := { id := 9, name := "graph π.png", size := 5000000000, mediaType := "image/png" }

def edit : Edit :=
  { intent := "insertText", text := some "é😀", value := "aé😀", checked := true,
    selectionStart := 1, selectionStop := 3, files := #[file] }

def location : Location :=
  { origin := "https://typeproof.test", path := "/p/1", query := "?a=b", fragment := "#c" }

def bytes : ByteArray := ByteArray.mk #[0, 1, 127, 128, 255]

def details : Array Detail := #[
  .none,
  .pointer pointer,
  .wheel pointer 0 (-120),
  .key { key := "s", code := "KeyS", modifiers := { control := true, alt := true },
         repeated := true, composing := true },
  .edit edit,
  .edit {},
  .transfer none "pasted" #[],
  .transfer (some pointer) "" #[file, { file with name := "graphs", isFolder := true }],
  .view view,
  .touch #[],
  .touch #[{ id := 0, x := 12.5, y := 700, offsetX := 0.25, offsetY := -3 }, { id := -7, x := 1, y := 2, offsetX := 3, offsetY := 1e300 }]
]

def events : Array Event := #[
  .environment { location, language := "en-GB", platform := "MacIntel", time := 1798000000000,
                 utcOffset := -330, view, pixelRatio := 1.5, dark := true },
  .environment { location, language := "", platform := "", time := 0, utcOffset := 0, view := { view with left := -1 }
                 pixelRatio := 1, dark := false, touch := true, note := some bytes, settings := some "theme=dark"
                 hasFocus := false },
  .moved location,
  .frame 16.625,
  .timer 4294967296,
  .socketOpened 1,
  .socketMessage 1 bytes,
  .socketClosed 1 1006 "",
  .responded 2 { status := 200, headers := #[("content-type", "text/html")], body := bytes },
  .requestFailed 2 "offline",
  .clipboard none,
  .clipboard (some "copied"),
  .fileRead 9 none,
  .fileRead 9 (some ByteArray.empty),
  .imageReady 3 1920 1080.5,
  .imageFailed 3,
  .nodeMeasured 16 box view,
  .textMeasured 5 8.4 11 3,
  .caretMeasured 5 box,
  .caretFound 5 none,
  .caretFound 5 (some (17, 40)),
  .clock (1798000000000, -300) #[],
  .clock (1798000000000.5, 0) #[(0, 0), (1767225600000, -300), (1782864000000, 345)],
  .inherited "edits" bytes,
  .written 7 true,
  .folderRead 9 #[] #[""],
  .folderRead 9 #[file] #["a", "é"],
  .reminded none,
  .reminded (some bytes),
  .notCopied
] ++ details.map (.dom .click 16 17 ·)

def kinds : Array EventKind := Id.run do
  let mut kinds := #[]
  for position in [0:256] do
    if let some kind := (Wire.decode (ByteArray.mk #[position.toUInt8]) : Option EventKind) then
      kinds := kinds.push kind
  return kinds

example (kind : EventKind) : EventKind.values[kind.ctorIdx]? = some kind := by cases kind <;> rfl

def segments : Array Segment := #[.move 0 0, .line 1 0, .curve 1 2 3 4 5 6, .close]

def steps : Array Draw := #[
  .resize 800 600, .save, .restore, .setTransform { a := 2, f := -1 }, .transform {},
  .fillColor { red := 1, green := 2, blue := 3 },
  .strokeColor { red := 0, green := 0, blue := 0, alpha := 0 }, .lineWidth 0.5, .lineCap .square,
  .lineJoin .bevel, .miterLimit 10, .lineDash #[3, 1] 2, .alpha 0.5, .blend "multiply",
  .clearRect box, .fillRect box, .strokeRect box, .path segments,
  .fill .evenOdd, .stroke, .clip .nonzero, .paintPaths (some .nonzero) false #[(1, 0, 0), (300, 5.5, 0)], .paintPaths none true #[],
  .image 3 box box true, .font "14px monospace", .text "∑ x" 1 2,
  .fillGradient (.linear 0 1 2 3 #[(0, { red := 1, green := 2, blue := 3 }), (1, default)]),
  .strokeGradient (.radial 0 1 2 3 4 5 #[(0.25, default)]), .beginLayer 80 600 true, .brightnessToAlpha,
  .endLayer 1.5 (-2)
]

def commands : Array Command := #[
  .createElement 16 "div", .createSvgElement 17 "path", .createText 18 "text", .setText 18 "",
  .setAttribute 16 "id" "root", .removeAttribute 16 "id", .setProperty 16 "value" (.text "x"),
  .setProperty 16 "scrollTop" (.number 12.5), .setProperty 16 "disabled" (.flag true),
  .setStyle 16 "--gap" "4px", .setClass 16 "open" false, .insert 3 16 none, .insert 16 18 (some 17),
  .remove 16, .focus 16, .blur 16, .select 16 0 4, .scrollTo 16 0 100, .reveal 16, .revealFocus,
  .capturePointer 16 (-1), .listen 0 .keyDown, .unlisten 0 .dragEnd, .preventDefault,
  .stopPropagation, .draw 20 steps, .savePath 1 segments, .forgetPath 1,
  .createImage 3 1 1 (ByteArray.mk #[1, 2, 3, 4]), .decodeImage 3 "image/jpeg" bytes,
  .forgetImage 3, .openSocket 1 "/socket", .send 1 bytes, .closeSocket 1,
  .fetch 2 "POST" "/x" #[("accept", "*/*")] .none, .fetch 2 "PUT" "/x" #[] (.bytes bytes),
  .fetch 2 "PUT" "/x" #[] (.file 9), .abort 2, .writeClipboard "c", .readClipboard,
  .startTimer 4 500, .stopTimer 4, .requestFrame, .readFile 9, .forgetFile 9,
  .download "a.pdf" "application/pdf" bytes, .setTitle "Typeproof", .setLocation "/p/2" true,
  .visit "https://lean-lang.org" true, .measureNode 16, .measureText 5 "14px serif" "fi",
  .measureCaret 5 18 2, .findCaret 5 10 20, .log "done", .readClock #[],
  .readClock #[0, 1767225600000, 1782864000000], .scrollBy 16 0 (-40.5), .store 7 "edits" bytes,
  .unstore 8 "edits", .inherit, .reload bytes, .keep "theme=dark", .unpackImage 3 bytes, .release "edits",
  .readFolder 9,
  .remember "ada p1" bytes 50 true, .remind "ada p1", .forget "ada "
]

def numbers : Array Nat :=
  #[0, 1, 127, 128, 16383, 16384, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 53, 2 ^ 64, 10 ^ 40]

def integers : Array Int :=
  numbers.flatMap fun (n : Nat) => #[(n : Int), -(n : Int)]

def survives {α : Type} [Emit α] [Parse α] [BEq α] (value : α) : Bool :=
  Wire.decode (Wire.encode value) == some value

/-- A cut-off encoding must fail rather than decode to something else. -/
def rejectsPrefixes {α : Type} [Emit α] [Parse α] (value : α) : Bool :=
  let encoded := Wire.encode value
  (List.range encoded.size).all fun size => (Wire.decode (α := α) (encoded.extract 0 size)).isNone

def check (name : String) (passed : Bool) : IO Bool := do
  unless passed do IO.eprintln s!"failed: {name}"
  return passed

def main : IO UInt32 := do
  let mut results := #[]
  for h : index in [0:events.size] do
    results := results.push (← check s!"event {index}" (survives events[index]))
    results := results.push (← check s!"event {index} cut off" (rejectsPrefixes events[index]))
  for h : index in [0:commands.size] do
    results := results.push (← check s!"command {index}" (survives commands[index]))
    results := results.push
      (← check s!"command {index} cut off" (rejectsPrefixes commands[index]))
  results := results.push (← check "every event kind" (kinds == EventKind.values && kinds.all survives))
  results := results.push (← check "naturals" (numbers.all survives))
  results := results.push (← check "integers" (integers.all survives))
  let joined := commands.foldl (fun out command => out ++ Wire.encode command) ByteArray.empty
  results := results.push
    (← check "a batch is its commands in order" (Command.encode commands == joined))
  let failures := results.filter (!·)
  IO.println s!"{results.size - failures.size} of {results.size} checks passed"
  return if failures.isEmpty then 0 else 1

import Web.Event

/-!
What Lean tells the browser to do. `typeproof_start` and `typeproof_dispatch` return commands encoded
one after another by `Command.encode`, and the shim carries them out in order before it sends the
next event.
-/

namespace Web

inductive Value where
  | text (value : String)
  | number (value : Float)
  | flag (value : Bool)
deriving Repr, BEq, Inhabited

def writeValue : Value → ByteArray → ByteArray
  | .text value, out => out.push 0 |> emit value
  | .number value, out => out.push 1 |> emit value
  | .flag value, out => out.push 2 |> emit value

def readValue : Parser Value := do
  match ← Parser.byte with
  | 0 => return .text (← parse)
  | 1 => return .number (← parse)
  | 2 => return .flag (← parse)
  | _ => .fail

instance : Emit Value := ⟨writeValue⟩
instance : Parse Value := ⟨readValue⟩

structure Color where
  red : UInt8
  green : UInt8
  blue : UInt8
  alpha : UInt8 := 255
deriving Repr, BEq, DecidableEq, Inhabited

def writeColor (color : Color) (out : ByteArray) : ByteArray :=
  out
    |> emit color.red
    |> emit color.green
    |> emit color.blue
    |> emit color.alpha

def readColor : Parser Color :=
  return { red := ← parse, green := ← parse, blue := ← parse, alpha := ← parse }

instance : Emit Color := ⟨writeColor⟩
instance : Parse Color := ⟨readColor⟩

/-- Sends `(x, y)` to `(a * x + c * y + e, b * x + d * y + f)`, as in PDF and the canvas. -/
structure Matrix where
  a : Float := 1
  b : Float := 0
  c : Float := 0
  d : Float := 1
  e : Float := 0
  f : Float := 0
deriving Repr, BEq, Inhabited

def writeMatrix (matrix : Matrix) (out : ByteArray) : ByteArray :=
  out
    |> emit matrix.a
    |> emit matrix.b
    |> emit matrix.c
    |> emit matrix.d
    |> emit matrix.e
    |> emit matrix.f

def readMatrix : Parser Matrix :=
  return {
    a := ← parse
    b := ← parse
    c := ← parse
    d := ← parse
    e := ← parse
    f := ← parse
  }

instance : Emit Matrix := ⟨writeMatrix⟩
instance : Parse Matrix := ⟨readMatrix⟩

inductive Segment where
  | move (x y : Float)
  | line (x y : Float)
  | curve (x1 y1 x2 y2 x y : Float)
  | close
deriving Repr, BEq, Inhabited

def writeSegment : Segment → ByteArray → ByteArray
  | .move x y, out => out.push 0 |> emit x |> emit y
  | .line x y, out => out.push 1 |> emit x |> emit y
  | .curve x1 y1 x2 y2 x y, out =>
    out.push 2 |> emit x1 |> emit y1 |> emit x2 |> emit y2 |> emit x |> emit y
  | .close, out => out.push 3

def readSegment : Parser Segment := do
  match ← Parser.byte with
  | 0 => return .move (← parse) (← parse)
  | 1 => return .line (← parse) (← parse)
  | 2 => return .curve (← parse) (← parse) (← parse) (← parse) (← parse) (← parse)
  | 3 => return .close
  | _ => .fail

instance : Emit Segment := ⟨writeSegment⟩
instance : Parse Segment := ⟨readSegment⟩

inductive FillRule where
  | nonzero
  | evenOdd
deriving Repr, BEq, DecidableEq, Inhabited

def FillRule.values : Array FillRule := #[.nonzero, .evenOdd]

instance : Emit FillRule := ⟨fun value out => out.push value.ctorIdx.toUInt8⟩
instance : Parse FillRule := ⟨.oneOf FillRule.values⟩

inductive LineCap where
  | butt
  | round
  | square
deriving Repr, BEq, DecidableEq, Inhabited

def LineCap.values : Array LineCap := #[.butt, .round, .square]

instance : Emit LineCap := ⟨fun value out => out.push value.ctorIdx.toUInt8⟩
instance : Parse LineCap := ⟨.oneOf LineCap.values⟩

inductive LineJoin where
  | miter
  | round
  | bevel
deriving Repr, BEq, DecidableEq, Inhabited

def LineJoin.values : Array LineJoin := #[.miter, .round, .bevel]

instance : Emit LineJoin := ⟨fun value out => out.push value.ctorIdx.toUInt8⟩
instance : Parse LineJoin := ⟨.oneOf LineJoin.values⟩

/-- Colors that change along a line, or from one circle to another. They go on past both ends. Each stop
has its place between them, from 0 to 1. -/
inductive Gradient where
  | linear (x1 y1 x2 y2 : Float) (stops : Array (Float × Color))
  | radial (x1 y1 r1 x2 y2 r2 : Float) (stops : Array (Float × Color))
deriving Repr, BEq, Inhabited

def writeGradient : Gradient → ByteArray → ByteArray
  | .linear x1 y1 x2 y2 stops, out =>
    out.push 0 |> emit x1 |> emit y1 |> emit x2 |> emit y2 |> emit stops
  | .radial x1 y1 r1 x2 y2 r2 stops, out =>
    out.push 1 |> emit x1 |> emit y1 |> emit r1 |> emit x2 |> emit y2 |> emit r2 |> emit stops

def readGradient : Parser Gradient := do
  match ← Parser.byte with
  | 0 => return .linear (← parse) (← parse) (← parse) (← parse) (← parse)
  | 1 =>
    return .radial (← parse) (← parse) (← parse) (← parse) (← parse) (← parse) (← parse)
  | _ => .fail

instance : Emit Gradient := ⟨writeGradient⟩
instance : Parse Gradient := ⟨readGradient⟩

/--
One step of drawing on a canvas. State such as colors and the transform carries over between
commands until the canvas is resized, which clears it.
-/
inductive Draw where
  /-- Sets the size in screen pixels. The size on the page comes from CSS. -/
  | resize (width height : Nat)
  | save
  | restore
  | setTransform (matrix : Matrix)
  | transform (matrix : Matrix)
  | fillColor (color : Color)
  | strokeColor (color : Color)
  | lineWidth (width : Float)
  | lineCap (cap : LineCap)
  | lineJoin (join : LineJoin)
  | miterLimit (limit : Float)
  | lineDash (lengths : Array Float) (offset : Float)
  | alpha (value : Float)
  /-- A CSS blend mode such as `"multiply"`, or `"source-over"` for the usual one. -/
  | blend (mode : String)
  | clearRect (box : Box)
  | fillRect (box : Box)
  | strokeRect (box : Box)
  /-- Replaces the current path. -/
  | path (segments : Array Segment)
  | fill (rule : FillRule)
  | stroke
  | clip (rule : FillRule)
  /-- Fills saved paths if there is a rule for that, and strokes each of them after that if `isStroked`. Each is moved by its own offset.
  This is the quick way to draw glyphs. -/
  | paintPaths (rule : Option FillRule) (isStroked : Bool) (paths : Array (PathId × Float × Float))
  /-- Draws the part of the image in `source`, in image pixels, into `target`. -/
  | image (image : ImageId) (source target : Box) (smooth : Bool)
  /-- A CSS font such as `"14px monospace"`. -/
  | font (font : String)
  | text (text : String) (x y : Float)
  /-- The places in it go by the transform that holds when something is filled with it. -/
  | fillGradient (gradient : Gradient)
  | strokeGradient (gradient : Gradient)
  /-- Draws on a new canvas from here on, with nothing on it and nothing set, until `endLayer`. `isRead` says
  that `brightnessToAlpha` will look at it. -/
  | beginLayer (width height : Nat) (isRead : Bool)
  /-- Makes each pixel as opaque as it is bright. -/
  | brightnessToAlpha
  /-- Goes back to the canvas before, and draws the layer there with its corner at this point. -/
  | endLayer (x y : Float)
deriving Repr, BEq, Inhabited

def writeDraw : Draw → ByteArray → ByteArray
  | .resize width height, out => out.push 0 |> emit width |> emit height
  | .save, out => out.push 1
  | .restore, out => out.push 2
  | .setTransform matrix, out => out.push 3 |> emit matrix
  | .transform matrix, out => out.push 4 |> emit matrix
  | .fillColor color, out => out.push 5 |> emit color
  | .strokeColor color, out => out.push 6 |> emit color
  | .lineWidth width, out => out.push 7 |> emit width
  | .lineCap cap, out => out.push 8 |> emit cap
  | .lineJoin join, out => out.push 9 |> emit join
  | .miterLimit limit, out => out.push 10 |> emit limit
  | .lineDash lengths offset, out => out.push 11 |> emit lengths |> emit offset
  | .alpha value, out => out.push 12 |> emit value
  | .blend mode, out => out.push 13 |> emit mode
  | .clearRect box, out => out.push 14 |> emit box
  | .fillRect box, out => out.push 15 |> emit box
  | .strokeRect box, out => out.push 16 |> emit box
  | .path segments, out => out.push 17 |> emit segments
  | .fill rule, out => out.push 18 |> emit rule
  | .stroke, out => out.push 19
  | .clip rule, out => out.push 20 |> emit rule
  | .paintPaths rule isStroked paths, out => out.push 21 |> emit rule |> emit isStroked |> emit paths
  | .image image source target smooth, out =>
    out.push 22 |> emit image |> emit source |> emit target |> emit smooth
  | .font font, out => out.push 23 |> emit font
  | .text text x y, out => out.push 24 |> emit text |> emit x |> emit y
  | .fillGradient gradient, out => out.push 25 |> emit gradient
  | .strokeGradient gradient, out => out.push 26 |> emit gradient
  | .beginLayer width height isRead, out =>
    out.push 27 |> emit width |> emit height |> emit isRead
  | .brightnessToAlpha, out => out.push 28
  | .endLayer x y, out => out.push 29 |> emit x |> emit y

def readDraw : Parser Draw := do
  match ← Parser.byte with
  | 0 => return .resize (← parse) (← parse)
  | 1 => return .save
  | 2 => return .restore
  | 3 => return .setTransform (← parse)
  | 4 => return .transform (← parse)
  | 5 => return .fillColor (← parse)
  | 6 => return .strokeColor (← parse)
  | 7 => return .lineWidth (← parse)
  | 8 => return .lineCap (← parse)
  | 9 => return .lineJoin (← parse)
  | 10 => return .miterLimit (← parse)
  | 11 => return .lineDash (← parse) (← parse)
  | 12 => return .alpha (← parse)
  | 13 => return .blend (← parse)
  | 14 => return .clearRect (← parse)
  | 15 => return .fillRect (← parse)
  | 16 => return .strokeRect (← parse)
  | 17 => return .path (← parse)
  | 18 => return .fill (← parse)
  | 19 => return .stroke
  | 20 => return .clip (← parse)
  | 21 => return .paintPaths (← parse) (← parse) (← parse)
  | 22 => return .image (← parse) (← parse) (← parse) (← parse)
  | 23 => return .font (← parse)
  | 24 => return .text (← parse) (← parse) (← parse)
  | 25 => return .fillGradient (← parse)
  | 26 => return .strokeGradient (← parse)
  | 27 => return .beginLayer (← parse) (← parse) (← parse)
  | 28 => return .brightnessToAlpha
  | 29 => return .endLayer (← parse) (← parse)
  | _ => .fail

instance : Emit Draw := ⟨writeDraw⟩
instance : Parse Draw := ⟨readDraw⟩

inductive Body where
  | none
  | bytes (data : ByteArray)
  /-- Uploads a file the user chose without reading it into Lean. -/
  | file (file : FileId)
deriving BEq, Inhabited

def writeBody : Body → ByteArray → ByteArray
  | .none, out => out.push 0
  | .bytes data, out => out.push 1 |> emit data
  | .file file, out => out.push 2 |> emit file

def readBody : Parser Body := do
  match ← Parser.byte with
  | 0 => return .none
  | 1 => return .bytes (← parse)
  | 2 => return .file (← parse)
  | _ => .fail

instance : Emit Body := ⟨writeBody⟩
instance : Parse Body := ⟨readBody⟩

inductive Command where
  | createElement (node : NodeId) (tag : String)
  | createSvgElement (node : NodeId) (tag : String)
  | createText (node : NodeId) (text : String)
  /-- For a text node, or an element with no children made by Lean. -/
  | setText (node : NodeId) (text : String)
  | setAttribute (node : NodeId) (name value : String)
  | removeAttribute (node : NodeId) (name : String)
  /-- Sets a JavaScript property, such as `value`, `checked`, or `disabled`. -/
  | setProperty (node : NodeId) (name : String) (value : Value)
  /-- Sets one CSS property. An empty value removes it. -/
  | setStyle (node : NodeId) (name value : String)
  | setClass (node : NodeId) (name : String) (present : Bool)
  /-- Puts `node` before a child of `parent`, or last. Moves it if it is already somewhere. -/
  | insert (parent node : NodeId) (before : Option NodeId)
  /-- Takes a node off the page and forgets it and everything in it, freeing their numbers. -/
  | remove (node : NodeId)
  | focus (node : NodeId)
  | blur (node : NodeId)
  /-- Selects part of an input or text area. -/
  | select (node : NodeId) (start stop : Nat)
  | scrollTo (node : NodeId) (left top : Float)
  /-- Scrolls as little as needed to show the node. -/
  | reveal (node : NodeId)
  /-- The same for whatever has the focus. -/
  | revealFocus
  /-- Sends the rest of a drag to this node even when the pointer leaves it. -/
  | capturePointer (node : NodeId) (pointer : Int)
  | listen (node : NodeId) (kind : EventKind)
  | unlisten (node : NodeId) (kind : EventKind)
  /-- Stops what the browser does by default. Only works in the answer to the event itself. -/
  | preventDefault
  /-- Keeps the event from outer nodes. Only works in the answer to the event itself. -/
  | stopPropagation
  | draw (canvas : NodeId) (steps : Array Draw)
  | savePath (path : PathId) (segments : Array Segment)
  | forgetPath (path : PathId)
  /-- Makes an image from rows of red, green, blue, and alpha bytes, ready at once. -/
  | createImage (image : ImageId) (width height : Nat) (pixels : ByteArray)
  /-- Decodes a file such as a JPEG. `Event.imageReady` or `Event.imageFailed` follows. -/
  | decodeImage (image : ImageId) (mediaType : String) (data : ByteArray)
  /-- Makes an image of what an `Unpacking` was written to, while the page goes on. `Event.imageReady` or `Event.imageFailed` follows. -/
  | unpackImage (image : ImageId) (unpacking : ByteArray)
  | forgetImage (image : ImageId)
  /-- A path such as `"/socket"` is resolved against the page. -/
  | openSocket (socket : SocketId) (url : String)
  | send (socket : SocketId) (data : ByteArray)
  | closeSocket (socket : SocketId)
  | fetch (request : RequestId) (method url : String) (headers : Array (String × String))
    (body : Body)
  /-- Gives up on a request. No event follows. -/
  | abort (request : RequestId)
  /-- In the answer to `copy` or `cut` this sets what is copied. Elsewhere it needs a recent click
  or key press. -/
  | writeClipboard (text : String)
  | readClipboard
  /-- Starting a timer that is already running restarts it. -/
  | startTimer (timer : TimerId) (milliseconds : Nat)
  | stopTimer (timer : TimerId)
  | requestFrame
  | readFile (file : FileId)
  | forgetFile (file : FileId)
  | download (name mediaType : String) (data : ByteArray)
  | setTitle (title : String)
  /-- Changes the address without loading a page. `push` adds a step to go back to. -/
  | setLocation (url : String) (push : Bool)
  /-- Leaves the page, or opens another one in a new tab. -/
  | visit (url : String) (newTab : Bool)
  | measureNode (node : NodeId)
  | measureText (request : RequestId) (font text : String)
  /-- Finds where the caret stands before a character of a text node. -/
  | measureCaret (request : RequestId) (node : NodeId) (position : Nat)
  /-- Finds the text under a point in the window. -/
  | findCaret (request : RequestId) (x y : Float)
  /-- Writes to the browser's console. -/
  | log (message : String)
  /-- Asks for the time now, and how far the clocks here are from UTC at each of `times`. That changes with
  summer time. Times are in milliseconds since 1970. -/
  | readClock (times : Array Float)
  /-- Scrolls on from where the browser has the node now. The last `scroll` event may be from before that. -/
  | scrollBy (node : NodeId) (left top : Float)
  /-- Keeps bytes under a name in the browser's storage, where they outlast the page. Every page has names
  of its own. `Event.written` follows once the disk has them. -/
  | store (write : WriteId) (name : String) (data : ByteArray)
  /-- Takes them out. `Event.written` follows, too. -/
  | unstore (write : WriteId) (name : String)
  /-- Takes over what other pages have stored, from each of them as soon as it is gone.
  `Event.inherited` follows for everything. That stays in the storage until this page takes it out. -/
  | inherit
  /-- Loads the page again once everything is in the storage. If the storage fails, the page stays. The next
  one gets the note in its first `Environment`. -/
  | reload (note : ByteArray)
  /-- Keeps what the person has set, for all pages that this browser opens from now on. Some browsers are told to
  keep nothing, and then this does nothing. -/
  | keep (settings : String)
  /-- Lets go of something that another page has stored. The next page to ask gets it, even while this one is still open. -/
  | release (name : String)
  | readFolder (folder : FileId)
  /-- Remembers a note under a name, for the next page in this browser that asks. Of all of them it remembers the last `most`. If this
  `isOpen`, it is also the one note that this window has for itself, also after it was loaded again. Otherwise it has none. -/
  | remember (name : String) (note : ByteArray) (most : Nat) (isOpen : Bool)
  /-- Asks for the note under a name. That of this window comes before one that others have left. `Event.reminded` follows at once. -/
  | remind (name : String)
  /-- Forgets all notes whose names start like this. -/
  | forget (start : String)
deriving BEq, Inhabited

def writeCommand : Command → ByteArray → ByteArray
  | .createElement node tag, out => out.push 0 |> emit node |> emit tag
  | .createSvgElement node tag, out => out.push 1 |> emit node |> emit tag
  | .createText node text, out => out.push 2 |> emit node |> emit text
  | .setText node text, out => out.push 3 |> emit node |> emit text
  | .setAttribute node name value, out => out.push 4 |> emit node |> emit name |> emit value
  | .removeAttribute node name, out => out.push 5 |> emit node |> emit name
  | .setProperty node name value, out => out.push 6 |> emit node |> emit name |> emit value
  | .setStyle node name value, out => out.push 7 |> emit node |> emit name |> emit value
  | .setClass node name present, out => out.push 8 |> emit node |> emit name |> emit present
  | .insert parent node before, out => out.push 9 |> emit parent |> emit node |> emit before
  | .remove node, out => out.push 10 |> emit node
  | .focus node, out => out.push 11 |> emit node
  | .blur node, out => out.push 12 |> emit node
  | .select node start stop, out => out.push 13 |> emit node |> emit start |> emit stop
  | .scrollTo node left top, out => out.push 14 |> emit node |> emit left |> emit top
  | .reveal node, out => out.push 15 |> emit node
  | .capturePointer node pointer, out => out.push 16 |> emit node |> emit pointer
  | .listen node kind, out => out.push 17 |> emit node |> emit kind
  | .unlisten node kind, out => out.push 18 |> emit node |> emit kind
  | .preventDefault, out => out.push 19
  | .stopPropagation, out => out.push 20
  | .draw canvas steps, out => out.push 21 |> emit canvas |> emit steps
  | .savePath path segments, out => out.push 22 |> emit path |> emit segments
  | .forgetPath path, out => out.push 23 |> emit path
  | .createImage image width height pixels, out =>
    out.push 24 |> emit image |> emit width |> emit height |> emit pixels
  | .decodeImage image mediaType data, out =>
    out.push 25 |> emit image |> emit mediaType |> emit data
  | .forgetImage image, out => out.push 26 |> emit image
  | .openSocket socket url, out => out.push 27 |> emit socket |> emit url
  | .send socket data, out => out.push 28 |> emit socket |> emit data
  | .closeSocket socket, out => out.push 29 |> emit socket
  | .fetch request method url headers body, out =>
    out.push 30 |> emit request |> emit method |> emit url |> emit headers |> emit body
  | .abort request, out => out.push 31 |> emit request
  | .writeClipboard text, out => out.push 32 |> emit text
  | .readClipboard, out => out.push 33
  | .startTimer timer milliseconds, out => out.push 34 |> emit timer |> emit milliseconds
  | .stopTimer timer, out => out.push 35 |> emit timer
  | .requestFrame, out => out.push 36
  | .readFile file, out => out.push 37 |> emit file
  | .forgetFile file, out => out.push 38 |> emit file
  | .download name mediaType data, out =>
    out.push 39 |> emit name |> emit mediaType |> emit data
  | .setTitle title, out => out.push 40 |> emit title
  | .setLocation url push, out => out.push 41 |> emit url |> emit push
  | .visit url newTab, out => out.push 42 |> emit url |> emit newTab
  | .measureNode node, out => out.push 43 |> emit node
  | .measureText request font text, out =>
    out.push 44 |> emit request |> emit font |> emit text
  | .measureCaret request node position, out =>
    out.push 45 |> emit request |> emit node |> emit position
  | .findCaret request x y, out => out.push 46 |> emit request |> emit x |> emit y
  | .log message, out => out.push 47 |> emit message
  | .readClock times, out => out.push 48 |> emit times
  | .scrollBy node left top, out => out.push 49 |> emit node |> emit left |> emit top
  | .store write name data, out => out.push 50 |> emit write |> emit name |> emit data
  | .unstore write name, out => out.push 51 |> emit write |> emit name
  | .inherit, out => out.push 52
  | .reload note, out => out.push 53 |> emit note
  | .keep settings, out => out.push 54 |> emit settings
  | .revealFocus, out => out.push 55
  | .unpackImage image unpacking, out => out.push 56 |> emit image |> emit unpacking
  | .release name, out => out.push 57 |> emit name
  | .readFolder folder, out => out.push 58 |> emit folder
  | .remember name note most isOpen, out =>
    out.push 59 |> emit name |> emit note |> emit most |> emit isOpen
  | .remind name, out => out.push 60 |> emit name
  | .forget start, out => out.push 61 |> emit start

def readCommand : Parser Command := do
  match ← Parser.byte with
  | 0 => return .createElement (← parse) (← parse)
  | 1 => return .createSvgElement (← parse) (← parse)
  | 2 => return .createText (← parse) (← parse)
  | 3 => return .setText (← parse) (← parse)
  | 4 => return .setAttribute (← parse) (← parse) (← parse)
  | 5 => return .removeAttribute (← parse) (← parse)
  | 6 => return .setProperty (← parse) (← parse) (← parse)
  | 7 => return .setStyle (← parse) (← parse) (← parse)
  | 8 => return .setClass (← parse) (← parse) (← parse)
  | 9 => return .insert (← parse) (← parse) (← parse)
  | 10 => return .remove (← parse)
  | 11 => return .focus (← parse)
  | 12 => return .blur (← parse)
  | 13 => return .select (← parse) (← parse) (← parse)
  | 14 => return .scrollTo (← parse) (← parse) (← parse)
  | 15 => return .reveal (← parse)
  | 16 => return .capturePointer (← parse) (← parse)
  | 17 => return .listen (← parse) (← parse)
  | 18 => return .unlisten (← parse) (← parse)
  | 19 => return .preventDefault
  | 20 => return .stopPropagation
  | 21 => return .draw (← parse) (← parse)
  | 22 => return .savePath (← parse) (← parse)
  | 23 => return .forgetPath (← parse)
  | 24 => return .createImage (← parse) (← parse) (← parse) (← parse)
  | 25 => return .decodeImage (← parse) (← parse) (← parse)
  | 26 => return .forgetImage (← parse)
  | 27 => return .openSocket (← parse) (← parse)
  | 28 => return .send (← parse) (← parse)
  | 29 => return .closeSocket (← parse)
  | 30 => return .fetch (← parse) (← parse) (← parse) (← parse) (← parse)
  | 31 => return .abort (← parse)
  | 32 => return .writeClipboard (← parse)
  | 33 => return .readClipboard
  | 34 => return .startTimer (← parse) (← parse)
  | 35 => return .stopTimer (← parse)
  | 36 => return .requestFrame
  | 37 => return .readFile (← parse)
  | 38 => return .forgetFile (← parse)
  | 39 => return .download (← parse) (← parse) (← parse)
  | 40 => return .setTitle (← parse)
  | 41 => return .setLocation (← parse) (← parse)
  | 42 => return .visit (← parse) (← parse)
  | 43 => return .measureNode (← parse)
  | 44 => return .measureText (← parse) (← parse) (← parse)
  | 45 => return .measureCaret (← parse) (← parse) (← parse)
  | 46 => return .findCaret (← parse) (← parse) (← parse)
  | 47 => return .log (← parse)
  | 48 => return .readClock (← parse)
  | 49 => return .scrollBy (← parse) (← parse) (← parse)
  | 50 => return .store (← parse) (← parse) (← parse)
  | 51 => return .unstore (← parse) (← parse)
  | 52 => return .inherit
  | 53 => return .reload (← parse)
  | 54 => return .keep (← parse)
  | 55 => return .revealFocus
  | 56 => return .unpackImage (← parse) (← parse)
  | 57 => return .release (← parse)
  | 58 => return .readFolder (← parse)
  | 59 => return .remember (← parse) (← parse) (← parse) (← parse)
  | 60 => return .remind (← parse)
  | 61 => return .forget (← parse)
  | _ => .fail

instance : Emit Command := ⟨writeCommand⟩
instance : Parse Command := ⟨readCommand⟩

def Command.encode (commands : Array Command) : ByteArray :=
  commands.foldl (fun out command => emit command out) ByteArray.empty

end Web

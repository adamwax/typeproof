import Tex.Engine.Files

/-!
# SyncTeX

A job can write one more file, `JOB.synctex`. It says from which line of which file the things on each page come, so that
a click in the PDF can lead to its source, and back. This is a port of `synctex.c`, which does the same in TeX Live's
engines. It is © 2008–2024 Jérôme Laurens, under the licence in `Tex/Synctex/LICENSE`.

After a list of the files comes the *content*: a record for each box and for the glue, kerns, rules and formulas in
hboxes, in the order in which TeX ships them out. Each one starts with a character for its kind, then come the number of
the file, the line, the place and the size. Characters have no source, because their nodes have no room for one. The end
of a run of them has a record, too, and that says how far the text in a box extends.
-/

namespace Tex.Engine

/-! ## Writing records -/

/-- Appends a number in decimal notation. -/
private def pushNumber (text : ByteArray) (n : Int32) : ByteArray :=
  if n < 0 then digits (text.push '-'.toUInt8) (-n).toUInt32 else digits text n.toUInt32
where
  digits (text : ByteArray) (n : UInt32) : ByteArray :=
    let text := if _ : n < 10 then text else digits text (n / 10)
    text.push ('0'.toUInt8 + (n % 10).toUInt8)
  termination_by n.toNat
  decreasing_by simp_all [UInt32.lt_iff_toNat_lt]; omega

private def addText (text : String) : Proc Unit := proc do (← env).synctexFile.modify (· ++ text.toUTF8)

/-- Appends a record of some kind for what comes from a line of a file and is at (`h`, `v`). -/
private def addRecord (kind : Char) (file line h v : Int32) (sizes : List Int32) : Proc Unit := proc do
  (← env).synctexFile.modify fun text =>
    let text := pushNumber (text.push kind.toUInt8) file
    let text := pushNumber (text.push ','.toUInt8) line
    let text := pushNumber (text.push ':'.toUInt8) h
    let text := pushNumber (text.push ','.toUInt8) v
    let text := match sizes with
      | [] => text
      | size :: sizes => sizes.foldl (init := pushNumber (text.push ':'.toUInt8) size) fun text size =>
        pushNumber (text.push ','.toUInt8) size
    text.push '\n'.toUInt8

/-- Appends the number of bytes since the last such line, which starts the next part of the file. -/
private def addAnchor : Proc Unit := proc do
  let size := Int32.ofNat (← (← env).synctexFile.get).size
  addText s!"!{size - (← syncAnchor.get)}\n"
  syncAnchor.set size
  syncCount.incr

/-- Appends what tells how to read the numbers in the records, before the first page or form. -/
private def addSettings : Proc Unit := proc do
  if ← hasSyncSettings.get then return
  hasSyncSettings.set true
  let isPdf := (← pdfOutput.get) > 0
  let mag ← mag.get
  let origin := if isPdf then 0 else 4736287
  addText <| s!"Output:{if isPdf then "pdf" else "dvi"}\nMagnification:{if mag > 0 then mag else 1000}\nUnit:1\n" ++
    s!"X Offset:{origin}\nY Offset:{origin}\nContent:\n"

/-! ## Files -/

/-- Starts the file. From here on, nodes keep the file and the line that they come from. -/
def startSynctex : Proc Unit := proc do
  writesSynctex.set true
  synctex.set (-1)
  addText "SyncTeX Version:1\n"

/-- Gives a number to the file that is about to be read, which `FileAccess` knows by this name. -/
def recordInput (name : String) : Proc Unit := proc do
  syncFiles.incr
  let file ← syncFiles.get
  curFile.set file
  let path := (← ((← env).files.path name).toBaseIO).toOption.getD name
  addText s!"Input:{file}:{path}\n"

/-- Ends the file and writes it, if there is anything in it. A page that the job gave up is left out. -/
def finishSynctexFile : Proc Unit := proc do
  let file := (← env).synctexFile
  let page ← syncPage.get
  if page != 0 then file.modify (·.extract 0 page.toNatClampNeg)
  if !(← hasSyncBoxes.get) then return
  addAnchor
  addText s!"Postamble:\nCount:{← syncCount.get}\n"
  addAnchor
  addText "Post scriptum:\n"
  let name := s!"{decode (← stringBytes (← jobName.get))}.synctex"
  if (← writeBytes name (← file.get)) && (← interaction.get) > batchMode then wterm s!"\nSyncTeX written on {name}."

/-! ## Pages and forms -/

/-- Records that a page starts. -/
def recordPageStart : Proc Unit := proc do
  addSettings
  syncPage.set (Int32.ofNat (← (← env).synctexFile.get).size)
  addAnchor
  addText s!"\{{(← totalPages.get) + 1}\n"
  syncCount.incr

/-- Records that a page ends. -/
def recordPageEnd : Proc Unit := proc do
  addAnchor
  addText s!"}{← totalPages.get}\n"
  syncCount.incr
  syncPage.set 0

/-- Whether macros have not turned the records off with `\synctex=0`. -/
@[inline] private def isRecording : TexM Bool := return (← synctex.get) != 0

/-- Whether boxes have records now. Those in forms have none, because a form can be in many places. -/
@[inline] private def recordsBoxes : TexM Bool := return (← isRecording) && (← syncForms.get) <= 0

def recordFormStart : Proc Unit := proc do
  addSettings
  if ← recordsBoxes then syncForms.incr

def recordFormEnd : Proc Unit := proc do
  addAnchor
  syncForms.decr

/-! ## Lists -/

/-- The current point, which counts from the corner of the paper of a PDF, or from the origin of a DVI page. -/
@[inline] private def pointH : TexM Scaled := do
  if ← isPdfOutput.get then return (← curH.get) + (← paperH.get) else curH.get
@[inline] private def pointV : TexM Scaled := do
  if ← isPdfOutput.get then return (← curV.get) + (← paperV.get) else curV.get

/-- Makes `p` the last node that SyncTeX has seen, which is at the current point. -/
private def see (p : Pointer) : Proc Unit := proc do
  syncNode.set p
  syncFile.set (← nodeFile p)
  syncLine.set (← nodeLine p)
  syncH.set (← pointH)
  syncV.set (← pointV)
  isKernWaiting.set false

/-- Appends a record for the last node. -/
private def addSeen (kind : Char) (sizes : List Int32) : Proc Unit := proc do
  addRecord kind (← syncFile.get) (← syncLine.get) (← syncH.get) (← syncV.get) sizes
  syncCount.incr

/-- Whether the node `p` comes from another line than the last one. -/
@[inline] private def isFromElsewhere (p : Pointer) : TexM Bool := do
  return (← nodeFile p) != (← syncFile.get) || (← nodeLine p) != (← syncLine.get)

/-- Whether the node `p` comes from a line of a file. -/
@[inline] private def hasSource (p : Pointer) : TexM Bool := return (← nodeFile p) > 0 && (← nodeLine p) > 0

/-- Appends the record of the kern that waits for one, if there is such a kern. -/
private def addWaitingKern : Proc Unit := proc do
  if ← isKernWaiting.get then addSeen 'k' [← width (← syncNode.get)]

/-- Records that TeX starts to ship out the box `p`, whose reference point is the current one. -/
def recordBoxStart (p : Pointer) (isVertical : Bool) : Proc Unit := proc do
  if !(← recordsBoxes) then return
  see p
  addSeen (if isVertical then '[' else '(') [← width p, ← height p, ← depth p]
  hasSyncBoxes.set true

/-- Records that TeX has shipped out all that is in the box `p`. -/
def recordBoxEnd (p : Pointer) (isVertical : Bool) : Proc Unit := proc do
  if !(← recordsBoxes) then return
  see p
  addText (if isVertical then "]\n" else ")\n")
  syncCount.incr

/-- Records a box with nothing in it. -/
def recordVoidBox (p : Pointer) : Proc Unit := proc do
  if !(← recordsBoxes) then return
  let isVertical := (← type p) == vlistNode
  if !isVertical then addWaitingKern
  see p
  addSeen (if isVertical then 'v' else 'h') [← width p, ← height p, ← depth p]

/-- Records where a run of characters ends. They count as coming from where the last node does. -/
def recordCharacters : Proc Unit := proc do
  if ← isRecording then addRecord 'x' (← syncFile.get) (← syncLine.get) (← pointH) (← pointV) []

/-- Records the start or the end of a formula. -/
def recordMath (p : Pointer) : Proc Unit := proc do
  if !(← recordsBoxes) then return
  if ← isFromElsewhere p then addWaitingKern
  see p
  addSeen '$' []

/-- Records that the form with this object number goes to the current point. -/
def recordForm (object : Int32) : Proc Unit := proc do
  syncH.set (← pointH)
  syncV.set (← pointV)
  if !(← recordsBoxes) then return
  addText s!"f{object}:{← syncH.get},{← syncV.get}\n"
  syncCount.incr

/-- Records the glue `p` once TeX has moved past it. In extended mode, glue that stretched or shrank becomes a kern, as in
e-TeX. Only SyncTeX can tell, because it leaves out most kerns, and a leader box is shipped out many times. -/
def recordGlue (p : Pointer) (isStretched : Bool) : Proc Unit := proc do
  if isStretched && (← eTeXMode.get) then
    deleteGlueRef (← gluePtr p)
    setType p kernNode
    setWidth p (← ruleWd.get)
  if !(← isRecording) || !(← hasSource p) then return
  see p
  if (← type p) == kernNode then addSeen 'k' [← width p] else addSeen 'g' []

/-- Records the rule `p` once TeX has moved past it. -/
def recordRule (p : Pointer) : Proc Unit := proc do
  if !(← isRecording) || !(← hasSource p) then return
  see p
  let depth ← ruleDp.get
  addSeen 'r' [← ruleWd.get, (← ruleHt.get) + depth, depth]

/-- Records the kern `p` in the hbox `box`. If it comes from the same line as the last node, or if it is the first node in
the box, it waits: only a node from another line makes it worth a record. -/
def recordKern (p box : Pointer) : Proc Unit := proc do
  if !(← isRecording) || !(← hasSource p) then return
  let isNew ← isFromElsewhere p
  if isNew then addWaitingKern
  let isFirst := (← syncNode.get) == box
  syncNode.set p
  syncFile.set (← nodeFile p)
  syncLine.set (← nodeLine p)
  isKernWaiting.set (!isNew || isFirst)
  if isNew && !isFirst then addSeen 'k' [← width p]

end Tex.Engine

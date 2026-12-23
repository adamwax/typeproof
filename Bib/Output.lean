import Bib.Scan

/-! # Writing the reference list (§321–§324) -/

namespace Bib

/-- §321. Ends the line of the reference list. White space at its end is left out, and so is a line with nothing else. -/
def endLine : BibM Unit :=
  modify fun state =>
    let line := state.outputLine
    let size := trimWhite line line.size
    { state with
      outputLine := .empty
      referenceList :=
        if size == 0 && !line.isEmpty then state.referenceList else state.referenceList ++ line.extract 0 size ++ "\n" }

/-- §323, §324. The place of the white space at which to break a line that is too long: the last that keeps it short enough,
or else the end of the first after that. -/
private def breakAt? (line : ByteArray) : Option Nat :=
  let shortEnough := ((List.range (maxPrintLine + 1)).drop minPrintLine).reverse.find? fun k => isWhite (line.get! k)
  shortEnough.or <|
    let start := skipWhile line (!isWhite ·) line.size (maxPrintLine + 1)
    if start < line.size then some (skipWhile line isWhite line.size start - 1) else none

private partial def breakLines : BibM Unit := do
  let line := (← get).outputLine
  if line.size > maxPrintLine then
    if let some position := breakAt? line then
      modify ({ · with outputLine := line.extract 0 position })
      endLine
      modify ({ · with outputLine := "  " ++ line.extract (position + 1) line.size })
      breakLines

/-- §322. Adds a text to the line, and breaks the line if it gets too long. -/
def write (text : ByteArray) : BibM Unit := do
  while (← get).outputLine.size + text.size > (← get).room.buffer do growBuffers
  modify fun state => { state with outputLine := state.outputLine ++ text }
  breakLines

end Bib

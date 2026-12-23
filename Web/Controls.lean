import Web.Icon

/-! Parts that several pages are made of. -/

namespace Web

/-- What is wrong with a form. -/
structure Complaint where
  /-- What effects call the field that it is about. -/
  field : String
  reason : String
deriving Repr, Inhabited

namespace Controls

variable {μ : Type}

open Html Attribute

/-- A button with words on it, and a picture before them if there is one. -/
def textButton (kind words : String) (message : μ) (icon : Option (Html μ) := none)
    (enabled : Bool := true) (shortcut : String := "") : Html μ :=
  button #[cls s!"action {kind}", disabled !enabled, onClick message] <|
    icon.toArray ++ #[textIn "span" #[cls "words"] words] ++
      if shortcut.isEmpty then #[] else #[textIn "span" #[cls "key"] shortcut]

/-- A button with only a picture. Its name is read aloud, and shows when the pointer rests on it. -/
def iconButton (name : String) (icon : Html μ) (message : μ) (isOn : Bool := false)
    (enabled : Bool := true) (kind : String := "only") : Html μ :=
  button #[classes [("action", true), (kind, true), ("on", isOn)], title name, label name,
    disabled !enabled, onClick message] #[icon]

/-- How many characters at the end of a file's name always show. -/
def fileNameEnd : Nat := 10

/-- The name of a file. Where there is no room for all of it, its middle is left out, because the names of figures often
differ only at the end. Its label keeps screen readers from making two words of it. -/
def fileName (name : String) (kind : String := "") : Html μ :=
  let start := name.length - fileNameEnd
  let parts := #[(name.take start).copy, (name.drop start).copy].filter (!·.isEmpty)
  span #[cls s!"file-name {kind}", label name, .attribute "dir" "auto"] (parts.map (textIn "span" #[]))

/-- A question over the page. Pressing outside it is an answer too. -/
def dialog (name : String) (dismiss : μ) (content : Array (Html μ)) : Html μ :=
  div #[cls "veil"] #[
    div #[cls "behind", .onEvent .mouseDown dismiss] #[],
    div #[cls "dialog", role "dialog", aria "modal" "true", label name]
      (#[textIn "h2" #[] name] ++ content)]

/-- Asks before something that cannot be taken back. Effects find the button for the safe answer as
`answer`. -/
def question (name explanation : String) (safe risky : String × μ) : Html μ :=
  dialog name safe.2 #[
    textIn "p" #[] explanation,
    div #[cls "choices"] #[
      button #[cls "action plain", .known "answer", onClick safe.2] #[.text safe.1],
      textButton "danger" risky.1 risky.2]]

/-- Something to decide about that has come up by itself. It lies at the edge of the page, and the caret and the keys stay where they
are, so that nobody answers it who only goes on writing. `keepFocus` is sent as soon as the pointer is pressed on it. -/
def aside (name : String) (keepFocus : μ) (content : Array (Html μ)) : Html μ :=
  node "section" #[cls "aside", role "alert", label name, .onEvent .mouseDown keepFocus]
    (#[textIn "h2" #[] name] ++ content)

/-- A field for a line of text. `known` is what effects call it. -/
def field (known words text hint : String) (typed : String → μ)
    (key : Key → Option μ := fun _ => none) (more : Array (Attribute μ) := #[]) : Html μ :=
  input <| #[cls "field", .known known, label words, placeholder hint, value text,
    .attribute "autocomplete" "off", .attribute "spellcheck" "false", onInput typed, onKey key] ++ more

/-- The id of what is said below a field. -/
private def noteOf (known : String) : String := s!"{known.replace " " "-"}-note"

/-- Has screen readers read that along with the field. -/
def isNoted (known : String) : Attribute μ := aria "describedby" (noteOf known)

/-- A field with its name above it. `completion` tells the browser and password managers what goes into it. -/
def labelledField (known words kind completion text : String) (typed : String → μ) : Html μ :=
  node "label" #[cls "labelled"] #[
    .text words,
    input #[cls "field", .known known, type kind, .attribute "name" known, .attribute "autocomplete" completion,
      .attribute "autocapitalize" "off", .attribute "spellcheck" "false", isNoted known, value text, onInput typed]]

/-- A field, or a row with one, above a sentence about it. That can have buttons in it, and says what is wrong if it `isComplaint`. -/
def explained (known : String) (isComplaint : Bool) (sentence : Array (Html μ)) (content : Html μ) : Html μ :=
  let note := if isComplaint then (node "p" #[cls "complaint", .id (noteOf known), role "alert"] sentence).keyed "complaint"
    else node "p" #[cls "muted", .id (noteOf known)] sentence
  div #[cls "noted"] (#[content] ++ if sentence.isEmpty then #[] else #[note])

/-- A field, or a row with one, above what there is to know about it. A complaint takes the place of that, so that nothing below moves. -/
def noted (known hint : String) (complaint : Option Complaint) (content : Html μ) : Html μ :=
  match complaint.filter (·.field == known) with
  | some { reason, .. } => explained known true #[.text reason] content
  | none => explained known false (if hint.isEmpty then #[] else #[.text hint]) content

/-- Opens the browser's file chooser. The files that are picked come with the message. -/
def filePicker (kind name : String) (content : Array (Html μ)) (picked : Array File → μ)
    (more : Array (Attribute μ)) (several : Bool := true) : Html μ :=
  node "label" #[cls kind, title name] <| content ++ #[
    input (#[cls "picker", type "file", label name, onEdit .change fun edit => picked edit.files] ++
      (if several then #[.attribute "multiple" ""] else #[]) ++ more)]

/-- Saves what is at an address. The server's name for it counts for more than `fileName`. -/
def downloadButton (name address : String) (fileName : String := "") : Html μ :=
  node "a" #[cls "action only", href address, .attribute "download" fileName, title name, label name]
    #[Icon.download]

/-- What is at the foot of the pages outside a project. The build puts the terms of everything in here at this address. -/
def foot (words : Array String := #[]) : Html μ :=
  node "footer" #[] <| words.map (textIn "span" #[]) ++
    #[textIn "a" #[href "/licences.txt", .attribute "target" "_blank", .attribute "rel" "noreferrer"] "Licences"]

end Controls

end Web

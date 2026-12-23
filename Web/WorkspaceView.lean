import Latex.Meaning
import Web.CommentsView
import Web.KeyRow
import Web.Workspace

/-! How an open project looks. -/

namespace Web

open Collab

namespace Workspace

variable {μ : Type}

open Html Attribute Controls

/-- The first letter of a name, to stand for a person. -/
def initial (name : String) : String :=
  match name.toList with
  | c :: _ => (String.singleton c).toUpper
  | [] => "?"

/-! ### The bar at the top -/

/-- How many letters there is room for. -/
def mostFaces : Nat := 8

/-- Everybody else who is in the project. A click on the letter of somebody goes to where they are. -/
def faces (workspace : Workspace) (tell : Msg → μ) : Array (Html μ) :=
  let nodes := workspace.files.tree.nodes
  let words (other : Other) : String := match other.presence.doc.filter nodes.contains with
    | some doc => s!"{other.user} is in {workspace.nameOf doc}"
    | none => s!"{other.user} is here"
  let face (other : Other) : Html μ :=
    let { user, presence, .. } := other
    let look := #[cls "face", .style "--person" (Palette.person user), title (words other)]
    if presence.doc.any nodes.contains then
      button (look ++ #[label s!"Go to where {user} is", onClick (tell (.visit user))]) #[.text (initial user)]
    else span look #[.text (initial user)]
  let others := workspace.others
  let shown := if others.size ≤ mostFaces then others else others.extract 0 (mostFaces - 1)
  let rest := others.extract shown.size
  shown.map (fun other => (face other).keyed other.user) ++
    if rest.isEmpty then #[]
    else #[(span #[cls "face more", title ("\n".intercalate (rest.map words).toList)] #[.text s!"+{rest.size}"]).keyed "+"]

/-- `others` are the buttons that every page has. -/
def bar (workspace : Workspace) (others : Array (Html μ)) (tell : Msg → μ) : Array (Html μ) :=
  let isMac := workspace.source.isMac
  #[textIn "span" #[cls "slash"] "/",
    textIn "h1" #[cls "name cut"] workspace.project.name,
    span #[cls "grow"] #[],
    div #[cls "people"] (workspace.faces tell),
    button #[cls "action share", title "People in this project", label "Share", onClick (tell .share)]
      #[Icon.people, textIn "span" #[cls "words"] "Share"],
    iconButton s!"Go to a file or run a command ({Keys.written isMac "K"})" Icon.search (tell .openChooser),
    div #[cls "others wide-only"] (#[
      iconButton "Show or hide the files" Icon.side (tell .toggleSide) (isOn := workspace.showsSide)] ++ others),
    iconButton (if workspace.follows then "The PDF follows the text" else "The PDF waits for Compile") Icon.follow
      (tell .toggleFollowing) (isOn := workspace.follows),
    if workspace.isLong then textButton "plain compile" "Stop" (tell .stop) (icon := some Icon.stop)
    else textButton "main compile" (if workspace.isBusy then "Compiling" else "Compile") (tell .compile)
      (shortcut := Keys.written isMac "⏎")]

/-! ### Files and outline -/

def outline (workspace : Workspace) (tell : Msg → μ) : Html μ :=
  let rowHeight := Reel.rowHeight 26 workspace.source.isTouch
  let (rows, count) := match workspace.source.shown?, workspace.picture with
    | some file, none =>
      let { lines, buffer, .. } := file.editor.shown
      let count := lines.tree.total.headings
      let here := lines.headingsUpTo (buffer.lineAt file.editor.shownCaret)
      let shown := workspace.outlineReel.rows rowHeight count
      let first := shown[0]?.getD 0
      let rows := (lines.headings first shown.size).mapIdx fun offset { line, depth, title } =>
        let index := first + offset
        button #[classes [("toc", true), ("here", index + 1 == here)], Reel.place rowHeight index,
            .style "--depth" (toString depth), onClick (tell (.goToLine line))]
          #[textIn "span" #[cls "cut"] (Latex.readableWith workspace.source.vocabulary.meanings title)]
      (rows, count)
    | _, _ => (#[], 0)
  div #[cls "side-outline rule"] #[
    div #[cls "heading"] #[textIn "h2" #[cls "title"] "Outline"],
    div (#[cls "side-part outline"] ++ Reel.watch (tell ∘ .scrollOutline)) <|
      if count = 0 then #[textIn "p" #[cls "muted hint"] "Sections of the open file are listed here."]
      else #[Reel.holder rowHeight count rows]]

/-! ### The source -/

/-- The field for a question, what came of it, and buttons to go through that. Effects call the field `known`. -/
def questionLine (known hint : String) (question : Question) (summary : String) (ask : Question.Change → μ) (previous next close : μ)
    (more : Array (Attribute μ) := #[]) : Array (Html μ) :=
  let toggle (words hint : String) (isOn : Bool) (change : Question.Change) : Html μ :=
    button #[classes [("action", true), ("only", true), ("on", isOn)], title hint, label hint,
      aria "pressed" (toString isOn), onClick (ask change)] #[.text words]
  #[field known hint question.query hint (ask ∘ .type)
      (fun key => if key.key == "Enter" then some (if key.modifiers.shift then previous else next) else none) more,
    textIn "span" #[cls "count", aria "live" "polite"] summary,
    toggle "Aa" "Match capitals" question.matchCase .toggleCase,
    toggle "ab" "Whole words only" question.wholeWord .toggleWord,
    iconButton "Previous match" Icon.up previous,
    iconButton "Next match" Icon.down next,
    span #[cls "grow"] #[],
    iconButton "Close" Icon.close close]

def finderView (finder : Finder) (canWrite : Bool) (tell : Finder.Msg → μ) : Html μ :=
  let more := if canWrite then
      #[iconButton "Replace" Icon.turn (tell .toggleReplacing) (isOn := finder.replacing)]
    else #[]
  let replacing := if finder.replacing && canWrite then #[(div #[cls "line"] #[
      field "replacement" "Replace with" finder.replacement "Replace with" (tell ∘ .typeReplacement)
        fun key => if key.key == "Enter" then some (tell .replace) else none,
      textButton "" "Replace" (tell .replace) (enabled := finder.chosen.isSome),
      textButton "" "All" (tell .replaceAll) (enabled := !finder.found.isEmpty)]).keyed "replacing"]
    else #[]
  (div #[cls "finder", role "search"] (#[
    div #[cls "line"] (more ++
      questionLine "find" "Find" finder.toQuestion finder.summary (tell ∘ .ask) (tell .previous) (tell .next) (tell .close))] ++
    replacing)).keyed "finder"

def logFinder (report : Report) (tell : Search.Msg → μ) : Array (Html μ) :=
  report.search.toArray.map fun search => (div #[cls "finder", role "search"] #[div #[cls "line"] <|
    questionLine LogSearch.fieldName "Find in the log" search.toQuestion search.summary
      (tell ∘ .ask) (tell .previous) (tell .next) (tell .close)
      #[.onEvent .focus (tell (.focused true)), .onEvent .blur (tell (.focused false))]]).keyed "finder"

/-- A file that cannot be edited here: the picture itself, or the reason and a way to download it. -/
def pictureView (workspace : Workspace) (doc : DocId) : Html μ :=
  let name := workspace.nameOf doc
  let address := Request.file workspace.project.id doc
  let shows := [".png", ".jpg", ".jpeg", ".gif", ".svg", ".webp"].any (name.toLower.endsWith ·)
  let reason := (workspace.refusal.filter (·.1 == doc)).toArray.map fun (_, reason) => textIn "p" #[] reason
  (div #[cls "picture"] #[
    if shows then node "img" #[.attribute "src" address, .attribute "alt" name] #[]
    else div #[cls "empty"] (#[textIn "p" #[cls "lead"] "This file cannot be edited here"] ++ reason ++ #[
      node "a" #[cls "action plain", href address, .attribute "download" name] #[
        Icon.download, .text "Download"]])]).keyed doc

/-- Why the server does not get anything now, and whether what the person has written needs this page. -/
private def waiting (workspace : Workspace) (reason : String) : Html μ :=
  let advice := if workspace.isKept then "Your edits are kept." else "Keep this page open."
  span #[cls "place is-warning"] #[.text s!"{reason} {advice}"]

/-- Whether everything written or picked here has reached the server, in words. -/
def saved (workspace : Workspace) (tell : Msg → μ) : Array (Html μ) :=
  match workspace.connection with
  | .connecting => #[textIn "span" #[cls "place"] "Connecting…"]
  | .offline _ => #[workspace.waiting "Offline.", textButton "" "Try now" (tell .reconnect)]
  | .online =>
    let say (words : String) : Array (Html μ) := #[textIn "span" #[cls "place"] words]
    if workspace.isStalled then #[workspace.waiting "The server cannot save."] else
    match workspace.arriving with
    | [] =>
      if !workspace.hauls.isEmpty then say "Reading the folder…"
      else if workspace.isSaving then say "Saving…"
      else if workspace.unreadable.any workspace.files.tree.nodes.contains then #[
        span #[cls "place is-warning"] #[.text "Some changes are missing."],
        textButton "" "Why?" (tell .explainMissing)]
      else say "Saved"
    | [(_, file)] => say s!"Uploading {file.name}…"
    | files => say s!"Uploading {files.length} files…"

/-- The line that the caret is in, and what else there is to say about where it is. -/
def caretPlace (file : OpenFile) : String × String :=
  let sheet := file.editor.shown
  let position := file.editor.shownCaret
  let line := sheet.buffer.lineAt position
  let selected : Nat := (file.editor.selections.inOrder.map fun (selection, _) => selection.stop - selection.start).sum
  let selected := if selected > 0 then s!" · {selected} selected" else ""
  (s!"Line {line + 1}", s!", column {position - sheet.buffer.lineStart line + 1}{selected}")

/-- The line below the source. What is in `minor` gives way first, and the last of it before the others. -/
def status (workspace : Workspace) (count : Count) (tell : Msg → μ) : Html μ :=
  let { comments, isMac, .. } := workspace.source
  let counted := count.badge workspace.showsCount (tell .toggleCount)
  let atCaret := match workspace.source.shown?.filter fun _ => workspace.showsText with
    | some file =>
      let (line, more) := caretPlace file
      #[comments.atCaret file isMac (tell ∘ .comments),
        div #[cls "place minor"] (#[textIn "span" #[cls "line"] line, textIn "span" #[cls "more"] more, .text " "] ++ counted)]
    | none => #[span #[cls "grow"] #[], div #[cls "place minor"] counted]
  div #[cls "status", .onEvent .mouseDown (tell .keepFocus)] <|
    #[workspace.report.badge (workspace.doing "Compiling" "Compiling…") (tell ∘ .report)] ++ atCaret ++ workspace.saved tell

/-- What stands in place of the source when no file is open. -/
def blank (workspace : Workspace) (tell : Msg → μ) : Html μ :=
  let (lead, hint) := if !workspace.isEmpty then ("No file is open", "Choose one from the list.")
    else if workspace.canEdit then
      ("An empty project", "Start with a short document, or bring the files that you have.")
    else ("An empty project", "Its files show here as soon as someone adds them.")
  let lead := (workspace.gone.map (·.words workspace.user)).getD lead
  let main? : Option (DocId × String) := do
    guard workspace.gone.isSome
    let root ← workspace.files.root
    return (root, ← workspace.files.tree.path root)
  let ways := match main? with
    | some (root, path) => #[textButton "main" s!"Open {path}" (tell (.files (.choose root)))]
    | none => if !workspace.isEmpty || !workspace.canEdit then #[]
      else #[div #[cls "ways"] #[
        textButton "main" "Start with main.tex" (tell .start) (enabled := !workspace.isStarting),
        (filePicker "action plain" "Upload files" #[Icon.upload, textIn "span" #[cls "words"] "Upload files"]
          (tell ∘ .files ∘ .upload none) #[]).keyed s!"upload {workspace.files.uploads}",
        textButton "plain" "Use Git" (tell (.showGit true)) (icon := some Icon.branch)]]
  let hint := if main?.isSome then #[] else #[textIn "p" #[] hint]
  (div #[cls "empty", role "status"] (#[textIn "p" #[cls "lead"] lead] ++ hint ++ ways)).keyed "empty"

/-- The comments on the file on screen, if they are listed. -/
def commentsPane (workspace : Workspace) (tell : Msg → μ) : Array (Html μ) :=
  match workspace.source.shown?.filter fun _ => workspace.listsComments with
  | none => #[]
  | some file =>
    let { comments, isMac, isTouch, canWrite, .. } := workspace.source
    let elsewhere := (comments.counts.toArray.filterMap fun (doc, count) => do
      guard (doc != file.doc)
      return (doc, ← workspace.files.tree.path doc, count)).qsort (·.2.1 < ·.2.1)
    #[(comments.pane file elsewhere (workspace.connection == .online) canWrite isMac isTouch (workspace.tab == .source)
      commentsWidth (tell ∘ .comments)).keyed "comments"]

/-- Has the keys of somebody who was writing in a text when it was closed. -/
def restField (tell : Msg → μ) : Html μ :=
  (node "textarea" #[cls "rest", .known Rest.fieldName, label "What you go on writing", tabIndex (-1),
    .attribute "autocomplete" "off", .attribute "autocapitalize" "off", .attribute "autocorrect" "off", .attribute "spellcheck" "false",
    onEdit .input fun edit => tell (.writeOn edit.value), onEvent .blur (tell .endWriting)] #[]).keyed "rest"

/-- Whether what the person writes changes the text or is only suggested, and for whoever can choose that, a way to do so. Where there
is little room, one button says which of the two it is. -/
def modes (workspace : Workspace) (tell : Msg → μ) : Array (Html μ) :=
  let { suggests, .. } := workspace.source
  let explained (suggests : Bool) : String :=
    if suggests then "What you write is a suggestion, which others can accept or reject" else "What you write changes the text"
  let mode (words : String) (isIt : Bool) : Html μ :=
    button #[classes [("mode", true), ("on", suggests == isIt)], title (explained isIt), aria "pressed" (toString (suggests == isIt)),
      onClick (tell (.suggest isIt))] #[.text words]
  if !workspace.showsText || !workspace.canComment then #[]
  else if !workspace.canEdit then
    #[span #[cls "only-suggests", title (explained true)] #[Icon.pencil, textIn "span" #[cls "words"] "Suggesting"]]
  else
    let words := if suggests then "Suggesting" else "Editing"
    #[div #[cls "modes", role "group", label "What happens with what you write"] #[mode "Edit" false, mode "Suggest" true],
      button #[classes [("action plain turn-mode", true), ("on", suggests)], title (explained suggests), label words,
        onClick (tell (.suggest !suggests))] #[Icon.pencil, textIn "span" #[cls "words"] words]]

def sourcePane (workspace : Workspace) (tell : Msg → μ) : Html μ :=
  let (folder, name) := Files.splitPath (workspace.chosenPath.getD "")
  let isOnline := workspace.connection == .online
  let content := match workspace.versions, workspace.picture, workspace.source.shown? with
    | some versions, _, file =>
      let lineCount := (file.map (·.editor.sheet.lines.lineCount)).getD 0
      versions.view lineCount isOnline (tell ∘ .versions)
    | none, some doc, _ => #[workspace.pictureView doc]
    | none, none, some file =>
      let source := workspace.source
      let (found, chosen) := match source.finder with
        | some finder => (finder.found, finder.chosen)
        | none => (#[], none)
      let finder := match source.finder with
        | some finder => #[finderView finder source.canWrite (tell ∘ .find)]
        | none => #[]
      let isTouch := source.isTouch
      let offered := (source.correcting?.map (·.view file.editor source.frame isTouch (tell ∘ .editor))) <|>
        source.offered?.map (·.view file.editor source.frame isTouch (tell ∘ .editor))
      let tints := if workspace.canComment then source.comments.tints file.comments else fun _ _ => #[]
      finder ++ #[(EditorView.view file.editor (workspace.others.caretsIn file) source.frame source.window file.notes found chosen
        source.wrongIn tints (fun suggestion => source.comments.chosen == some (.suggestion suggestion)) source.takesText source.landing
        source.finger offered (tell ∘ .editor)).keyed "editor"]
    | none, none, none =>
      #[if workspace.isExpecting then (EditorView.waiting (tell ∘ .editor)).keyed "editor" else workspace.blank tell]
  let commenting := match workspace.source.shown?.filter fun _ => workspace.showsText && workspace.canComment with
    | some file => workspace.modes tell ++ workspace.source.comments.tools file workspace.source.isMac (tell ∘ .comments)
    | none => #[]
  let (since, tools) := match workspace.versions with
    | some versions => versions.tools isOnline workspace.canEdit (tell ∘ .versions)
    | none => (#[], commenting ++ (if workspace.picture.isNone then #[
        iconButton "Earlier versions of this file" Icon.history (tell .openVersions) (kind := "only earlier")] else #[]) ++ #[
        iconButton s!"Find ({Keys.written workspace.source.isMac "F"})" Icon.search
          (tell (.find (.open_ false))) (isOn := workspace.source.finder.isSome)] ++
        if workspace.picture.isSome then #[] else #[
          iconButton s!"Show this place in the PDF ({Keys.written workspace.source.isMac "⏎" (shift := true)})" Icon.toPdf
            (tell .showInPdf) (enabled := !workspace.viewer.book.sizes.isEmpty) (kind := "only to-pdf")])
  let isAwaited := workspace.awaited.isSome
  let since := if isAwaited then #[textIn "span" #[cls "since opening"] "opening…"] else since
  let heading := if name.isEmpty then #[] else #[div #[cls "heading", .onEvent .mouseDown (tell .keepFocus)] <|
      #[span #[cls "path"] <| (if folder.isEmpty then #[] else #[textIn "span" #[cls "cut muted"] s!"{folder}/"]) ++
        #[fileName name "title"] ++ since,
      span #[cls "grow"] #[]] ++ tools]
  let panel := if workspace.report.isOpen then
      #[(workspace.report.panel (tell ∘ .report) (tell .keepFocus) (logFinder workspace.report (tell ∘ .report ∘ .find))).keyed "problems"]
    else #[]
  let { isTouch, frame, canWrite, .. } := workspace.source
  let comment := if workspace.canComment then some (tell (.comments .start)) else none
  let keys := match workspace.versions, workspace.picture, workspace.source.shown?, isTouch && frame.focused with
    | none, none, some file, true =>
      #[(KeyRow.view file.editor canWrite comment (tell ∘ .editor) (tell .keepFocus)).keyed "keys"]
    | _, _, _, _ => #[]
  let count := if workspace.versions.isNone then workspace.count else {}
  let card := if workspace.showsCount && count.summary?.isSome then
      #[(count.card (tell .toggleCount) (tell .keepFocus)).keyed "count"]
    else #[]
  let rest := if workspace.rest.isSome then #[restField tell] else #[]
  div #[classes [("pane", true), ("shown", workspace.tab == .source)],
      .style "flex" (if workspace.versions.isSome then "1 1 0" else s!"{workspace.share} 1 0")]
    (heading ++ #[(div #[classes [("source", true), ("pane", true), ("leaving", isAwaited)]] (content ++ card ++ rest)).keyed "source"] ++
      keys ++ panel ++ #[workspace.status count tell])

/-! ### The PDF -/

def pdfPane (workspace : Workspace) (tell : Msg → μ) : Html μ :=
  let viewer := workspace.viewer
  let places := viewer.places
  let report := workspace.report
  let empty := div #[cls "empty"] <|
    match workspace.doing "Setting" "Setting the pages…", viewer.complaint, report.succeeded with
      | some words, _, _ => #[textIn "p" #[cls "lead"] words]
      | none, some reason, _ => #[textIn "p" #[cls "lead"] "This PDF cannot be shown", textIn "p" #[] reason]
      | none, none, some false => if report.lacksRoom then #[
          textIn "p" #[cls "lead"] "The server’s disk is full, so there is no PDF yet",
          textIn "p" #[] "It comes by itself once there is room again."]
        else #[
          textIn "p" #[cls "lead"] "TeX stopped, so there is no PDF",
          textIn "p" #[] "The problems below the source say why.",
          textButton "plain" "Show the problems" (tell (.report .toggle)) (enabled := !report.isOpen)]
      | none, none, _ => #[
          textIn "p" #[cls "lead"] "The PDF appears here",
          textIn "p" #[] "Compile the project to see its pages beside the source."]
  let fileName := s!"{workspace.project.name}.pdf"
  let find := fun message => tell (.viewer (.find message))
  let finder := viewer.search.toArray.map fun search => (div #[cls "finder", role "search"] #[div #[cls "line"] <|
    questionLine viewer.findName "Find in the PDF" search.toQuestion (search.summary places.size)
      (find ∘ .ask) (find .previous) (find .next) (find .close)
      #[.onEvent .focus (find (.focused true)), .onEvent .blur (find (.focused false))]]).keyed "finder"
  div #[classes [("pane", true), ("pdf", true), ("shown", workspace.tab == .pdf)],
      .style "flex" s!"{1 - workspace.share} 1 0"] <|
    #[div #[cls "heading", .onEvent .mouseDown (tell .keepFocus)] <|
      if places.isEmpty then #[textIn "h2" #[cls "title"] "PDF"]
      else #[iconButton "Show this place in the source" Icon.toSource (tell .showInSource)] ++
        viewer.tools places fileName workspace.source.isTouch (tell ∘ .viewer)] ++
    finder ++ #[(viewer.view places empty (tell ∘ .viewer)).keyed "viewer"]

/-! ### All of it -/

def divider (known : String) (which : Divider) (held : Option Divider) (tell : Msg → μ) : Html μ :=
  (div #[classes [("splitter", true), ("held", held == some which)], .known known, role "separator",
    aria "orientation" "vertical", onPointer .pointerDown (tell ∘ .hold which),
    .on .pointerMove (fun
      | .pointer pointer => if held == some which then some (tell (.drag pointer)) else none
      | _ => none),
    .onEvent .pointerUp (tell .release), .onEvent .pointerCancel (tell .release)] #[]).keyed known

def view (workspace : Workspace) (tell : Msg → μ) : Array (Html μ) :=
  let tab (words : String) (tab : Tab) : Html μ :=
    textButton (if workspace.tab == tab then "on" else "") words (tell (.showTab tab))
  let side := if workspace.showsSide || workspace.tab == .files then #[
      (div #[classes [("pane", true), ("side", true), ("shown", workspace.tab == .files)],
          .style "width" s!"{workspace.sideWidth}px"] #[
        workspace.files.view workspace.chosen workspace.canEdit workspace.source.isTouch
          (Request.zip workspace.project.id) (tell (.showGit true)) (tell ∘ .files),
        workspace.outline tell]).keyed "side",
      divider "side divider" .side workspace.held tell]
    else #[]
  let beside := match workspace.versions with
    | some versions => #[(versions.pane (workspace.tab == .source) workspace.source.isTouch (tell ∘ .versions)).keyed "versions"]
    | none => workspace.commentsPane tell ++
        #[divider "middle divider" .middle workspace.held tell, (workspace.pdfPane tell).keyed "pdf"]
  let progress := if workspace.isBusy then #[(div #[cls "progress"] #[]).keyed "progress"] else #[]
  progress ++ #[
    (div #[cls "tabs"] #[tab "Files" .files, tab "Source" .source, tab "PDF" .pdf]).keyed "tabs",
    -- Another project gets elements of its own. In those of the last one, the browser would only tell what has another size now.
    (div #[cls "work"] (side ++ #[(workspace.sourcePane tell).keyed "middle"] ++ beside)).keyed s!"work {workspace.project.id}"]

/-- What floats over the page. -/
def overlay (workspace : Workspace) (tell : Msg → μ) : Array (Html μ) :=
  let members := match workspace.members with
    | some members => #[(members.view workspace.user (workspace.project.role == .owner)
        (tell ∘ .members)).keyed "members"]
    | none => #[]
  let chooser := match workspace.chooser with
    | some chooser => #[(chooser.view (tell ∘ .chooser)).keyed "chooser"]
    | none => #[]
  let git := if workspace.showsGit then
      #[(Cloning.view workspace.project workspace.gitCommand workspace.isEmpty (tell .copyGitCommand)
        (tell (.showGit false))).keyed "git"]
    else #[]
  let dictionary := if workspace.showsDictionary then
      let { spelling, isTouch, .. } := workspace.source
      #[(Dictionary.view spelling.lessons isTouch (tell ∘ .unlearn) (tell (.showDictionary false))).keyed "dictionary"]
    else #[]
  let deciding := workspace.source.comments.overlay workspace.source.comment? (tell ∘ .comments)
  workspace.files.overlay (tell ∘ .files) ++ members ++ git ++ dictionary ++ deciding ++ chooser

end Workspace

end Web

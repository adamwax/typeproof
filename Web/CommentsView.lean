import Web.Controls
import Web.Keys
import Web.OpenFile
import Web.Palette

/-! How the comments on a file, and what people suggest in it, are listed beside it. -/

namespace Web

open Collab

namespace Comments

variable {μ : Type}

open Html Attribute Controls

/-- What a card in the list shows besides the comment itself. -/
private structure Card where
  /-- Why its words are not in the text any more. -/
  missing? : Option String
  /-- What there is to wait for, if the server does not have all of it and will not for a while. -/
  waiting : Option String
  /-- Whether the person is at this comment. -/
  isChosen : Bool
  /-- Whether the Tab key leads to it. Other keys go on from there. -/
  isReachable : Bool
  /-- Whether the clock has told when everything in it was said. How that is written depends on the day. -/
  isDated : Bool
  today : Int
  answer : String
  /-- What the person is putting in place of some remarks. -/
  revised : List (DeedId × String)
  /-- Whether the fields in it take what the person types. -/
  canWrite : Bool
deriving Hashable

/-- The keys that the list uses. Its fields keep them to themselves. -/
private def onListKey (isMac : Bool) (message : Key → μ) : Attribute μ :=
  onKey fun key =>
    if ["ArrowDown", "ArrowUp", "Home", "End", "Enter", "Escape"].contains key.key || (Keys.takesBack? isMac key).isSome then
      some (message key)
    else none

/-- When something was said, in few words and exactly. What the server does not have yet was said just now. -/
private def when_ (comments : Comments) (time : Time) : String × String :=
  let { moments, now, isAmerican, .. } := comments
  if time = 0 then ("now", "now")
  else (moments[time]?.map fun moment =>
    (moment.briefly now isAmerican, s!"{moment.dayName now.day isAmerican} at {moment.clock isAmerican}")).getD ("", "")

/-- Why the words of a comment are not in the text any more. That somebody only suggests to delete them can still change. -/
private def missing? (comments : Comments) (file : OpenFile) (mark : Mark) (words : String) : Option String :=
  if !mark.isGone then none
  else
    let struck := file.editor.sheet.suggested.struckIn mark.span.start mark.span.stop
    some <| match struck.find? (·.words.contains words) with
      | some { id := { author, .. }, .. } =>
        s!"{if author == comments.user then "You suggest" else s!"{author} suggests"} deleting this text."
      | none => if ("".intercalate (struck.toList.map (·.words))).contains words then "People suggest deleting this text."
        else "This text is gone."

/-- The words that a comment is about. -/
private def quote (words : String) (missing? : Option String) : Array (Html μ) :=
  #[textIn "p" #[cls "quote", .attribute "dir" "auto"] (words.take 300).copy] ++
    missing?.toArray.map (textIn "p" #[cls "muted"])

/-- A field for something to say, with its buttons. Presses on it do not choose the comment that it is in. -/
private def writing (comments : Comments) (field : Field) (name hint words : String) (canWrite isMac : Bool) (tell : Msg → μ) :
    Html μ :=
  (div #[cls "writing", onClick (tell .stay)] #[
    node "textarea" (#[cls "field", .known field.name, label name, placeholder hint, .attribute "rows" "1", .attribute "dir" "auto",
      .attribute "maxlength" (toString Comment.longest), value ((comments.text? field).getD ""),
      onInput (tell ∘ .type field), onListKey isMac (tell ∘ .pressIn field)] ++
      if canWrite then #[] else #[.attribute "readonly" ""]) #[],
    div #[cls "choices"] #[
      textButton "" "Cancel" (tell (.cancel field)),
      textButton "main" words (tell (.submit field)) (shortcut := Keys.written isMac "⏎")]]).keyed field.name

/-- A button on a comment. The Tab key only leads to those of the comment that the person is at. -/
private def tool (name : String) (icon : Html μ) (isReachable : Bool) (message : μ) : Html μ :=
  button #[cls "action only", title name, label name, tabIndex (if isReachable then 0 else -1), onClick message] #[icon]

/-- What someone has said. `kind` tells whether that is the comment itself or an answer. -/
private def remarkView (comments : Comments) (comment : CommentId) (card : Card) (isMac : Bool) (tell : Msg → μ)
    (kind : String) (remark : Remark) : Html μ :=
  let { id := deed, author, time, text := said, revised } := remark
  if (card.revised.lookup deed).isSome then
    writing comments (.revise comment deed) "Change what you said" "Say it in other words" "Save" card.canWrite isMac tell
  else
    let isOwn := author == comments.user
    let changing := if isOwn
      then #[tool s!"Change this {kind}" Icon.pencil card.isReachable (tell (.revise comment deed))] else #[]
    let deleting := if isOwn || comments.role == .owner
      then #[tool s!"Delete this {kind}" Icon.trash card.isReachable (tell (.askToWithdraw comment deed))] else #[]
    let (brief, exact) := comments.when_ time
    let (brief, exact) := match revised with
      | some time => (s!"{brief} · changed", s!"{exact}, changed {(comments.when_ time).2}")
      | none => (brief, exact)
    (div #[cls "remark"] #[
      div #[cls "said-by"] (#[
        textIn "span" #[cls "author cut", title author, .style "--person" (Palette.person author)] author,
        textIn "span" #[cls "muted cut", title exact] brief] ++ changing ++ deleting),
      textIn "p" #[cls "said", .attribute "dir" "auto"] said]).keyed deed

/-- Who began a comment, and what it says in one line. The words that it is about can come in between. -/
private def inOneLine (comment : Comment) (about : String := "") : String :=
  let { author, text := said, .. } := comment.remarks.head?.getD default
  let answers := match comment.remarks.length - 1 with
    | 0 => ""
    | 1 => " · 1 answer"
    | count => s!" · {count} answers"
  s!"{author}{about}: {said}{answers}"

/-- What every card in the list has. `words` are what screen readers say for it. -/
private def cardOf (item : Item) (words : String) (isChosen isReachable isGone isMac : Bool) (tell : Msg → μ) : Attributes μ :=
  #[classes [("card", true), ("here", isChosen), ("gone", isGone)], .known item.name, label words,
    aria "current" (toString isChosen), tabIndex (if isReachable then 0 else -1),
    onClick (tell (.choose item)), onListKey isMac (tell ∘ .press item)]

private def commentView (comments : Comments) (id : CommentId) (comment : Comment) (card : Card) (isMac : Bool) (tell : Msg → μ) :
    Attributes μ × Children μ :=
  let { words, remarks, done, .. } := comment
  let first := remarks.head?.getD default
  let name := inOneLine comment s!" on “{(words.take 100).copy}”"
  let settling := if done.isSome then textButton "plain" "Open again" (tell (.settle id false))
    else tool "Done" Icon.check card.isReachable (tell (.settle id true))
  let settled := done.toArray.map fun (user, time) =>
    let (brief, exact) := comments.when_ time
    textIn "p" #[cls "muted", title exact] s!"Done, says {user} · {brief}"
  let waiting := card.waiting.toArray.map (textIn "p" #[cls "muted"])
  let answering := if card.isChosen || !card.answer.isEmpty then
      #[writing comments (.answer id) s!"Answer to {first.author}"
        (if done.isSome then "Answer, and open it again" else "Answer") "Answer" card.canWrite isMac tell]
    else #[]
  (cardOf (.comment id) name card.isChosen card.isReachable card.missing?.isSome isMac tell,
    #[div #[cls "about"] #[div #[cls "grow"] (quote words card.missing?), settling]] ++
      remarks.toArray.mapIdx (fun place => remarkView comments id card isMac tell (if place = 0 then "comment" else "answer")) ++
      settled ++ waiting ++ answering)

/-- What a card shows of a suggestion. -/
private structure SuggestionCard where
  suggestion : SuggestionId
  excerpt : Array (Fate × String)
  words : String
  /-- When its author last changed it, in few words and exactly. -/
  time : String × String
  isChosen : Bool
  isReachable : Bool
deriving Hashable

/-- The buttons that accept and reject a suggestion, as far as the person can do that. -/
private def deciding (comments : Comments) (suggestion : SuggestionId) (button : String → Html μ → Bool → Html μ) :
    Array (Html μ) :=
  (if comments.canDecide suggestion true then #[button "Accept" Icon.check true] else #[]) ++
    if comments.canDecide suggestion false then
      #[button (if suggestion.author == comments.user then "Take back" else "Reject") Icon.close false]
    else #[]

private def suggestionView (comments : Comments) (card : SuggestionCard) (isMac : Bool) (tell : Msg → μ) :
    Attributes μ × Children μ :=
  let { suggestion, excerpt, words, time := (brief, exact), isChosen, isReachable } := card
  let { author, .. } := suggestion
  let shown := excerpt.map fun (fate, words) => match fate with
    | .kept => .text (EditorView.visible words)
    | .added => textIn "ins" #[] (EditorView.visible words)
    | .gone => textIn "del" #[] (EditorView.visible words)
  (cardOf (.suggestion suggestion) words isChosen isReachable false isMac tell,
    #[div #[cls "about"] (#[node "p" #[cls "excerpt grow", .attribute "dir" "auto"] shown] ++
        comments.deciding suggestion fun name icon isAccepted =>
          tool name icon isReachable (tell (.decide suggestion isAccepted))),
      div #[cls "said-by"] #[
        textIn "span" #[cls "author cut", title author, .style "--person" (Palette.person author)] author,
        textIn "span" #[cls "muted cut", title exact] brief]])

/-- Buttons that decide about all that people suggest in a file, and about all that each of them does. Whoever cannot decide about
others can take back all of their own. -/
private def wholesale (comments : Comments) (suggestions : Array Proposal) (tell : Msg → μ) : Children μ :=
  let line (key : String) (content : Array (Html μ)) : Html μ := (div #[cls "wholesale"] content).keyed key
  let counts := suggestions.foldl (init := (#[] : Array (UserId × Nat))) fun counts { id := { author, .. }, .. } =>
    match counts.findIdx? (·.1 == author) with
    | some place => counts.modify place fun (author, count) => (author, count + 1)
    | none => counts.push (author, 1)
  if comments.role.covers .editor then
    if suggestions.size < 2 then #[]
    else
      let each := if counts.size < 2 then #[] else counts.map fun (author, count) =>
        let decide (name : String) (icon : Html μ) (isAccepted : Bool) : Html μ :=
          iconButton s!"{name} all that {author} suggests" icon (tell (.decideAll (some author) isAccepted))
        line s!"all of {author}" #[
          textIn "span" #[cls "author cut", .style "--person" (Palette.person author)] author,
          textIn "span" #[cls "muted grow"] (toString count), decide "Accept" Icon.check true, decide "Reject" Icon.close false]
      #[line "all" #[textIn "span" #[cls "cut grow"] s!"{suggestions.size} suggestions",
        textButton "" "Accept all" (tell (.decideAll none true)), textButton "" "Reject all" (tell (.decideAll none false))]] ++ each
  else
    let own := (counts.find? (·.1 == comments.user)).elim 0 (·.2)
    if own < 2 then #[]
    else #[line "all" #[textIn "span" #[cls "cut grow"] s!"{own} of your suggestions",
      textButton "" "Take all back" (tell (.decideAll (some comments.user) false))]]

/-- The comments and suggestions in the order of the text, and among them the comment that the person is starting. -/
private def cards (comments : Comments) (file : OpenFile) (isOnline canWrite isMac isTouch : Bool) (tell : Msg → μ) : Children μ :=
  let entries := file.entries comments
  let items := entries.map (·.item)
  let reachable := comments.chosen.filter items.contains <|> items[0]?
  let { buffer, .. } := file.editor.sheet
  let cards := entries.map fun entry =>
    let item := entry.item
    let (isChosen, isReachable) := (comments.chosen == some item, reachable == some item)
    match entry with
    | .comment { id := name, comment, mark, isUnsaid } =>
      let card : Card := {
        missing? := comments.missing? file mark comment.words, isChosen, isReachable, canWrite
        waiting := if !isUnsaid then none
          else if !isOnline then some "Is sent once you are back online."
          else if file.comments.isPostponed then some "The server cannot save this yet."
          else none
        isDated := (comments.unknownTimesOf comment).isEmpty, today := comments.now.day.toEpochDay.toInt
        answer := (comments.text? (.answer name)).getD ""
        revised := comments.fields.filterMap fun
          | (.revise other remark, said) => if other == name then some (remark, said) else none
          | _ => none }
      (lastingNode "article" (toString (hash (comment, card)))
        fun _ => commentView comments name comment card isMac tell).keyed name
    | .suggestion proposal =>
      let card : SuggestionCard := {
        suggestion := proposal.id, excerpt := proposal.excerpt buffer, words := proposal.sentence buffer comments.user
        time := comments.when_ (Proposal.minuteOf proposal.time), isChosen, isReachable }
      (lastingNode "article" (toString (hash card)) fun _ => suggestionView comments card isMac tell).keyed item.name
  let suggestions := entries.filterMap fun
    | .suggestion proposal => some proposal
    | .comment _ => none
  let above := comments.wholesale suggestions tell
  match file.comments.draft with
  | some { mark, words, .. } =>
    let place := (entries.findIdx? (mark.span.start < ·.start)).getD entries.size
    let draft := div #[cls "card here"] (quote words (comments.missing? file mark words) ++ #[
      writing comments (.start file.doc) s!"New comment on “{(words.take 100).copy}”" "What do you want to say about this?" "Comment"
        canWrite isMac tell])
    above ++ cards.insertIdx! place (draft.keyed "draft")
  | none =>
    if !cards.isEmpty then above ++ cards
    else
      let hint := if comments.showsDone then "Nothing is done yet."
        else if (file.comments.listed comments.all comments.user).isEmpty then
          let way := if isTouch then "tap Comment" else s!"press {Keys.written isMac "M" (alt := true)}"
          s!"Nobody has said anything about this file. Select some of its text and {way} to start."
        else "Everything here is done."
      #[textIn "p" #[cls "muted hint"] hint]

/-- The comments and suggestions in a file, in a pane of their own. `elsewhere` tells how many comments there are on other files, with
the paths of those. -/
def pane (comments : Comments) (file : OpenFile) (elsewhere : Array (DocId × String × Nat))
    (isOnline canWrite isMac isTouch isShown : Bool) (width : Float) (tell : Msg → μ) : Html μ :=
  let version := s!"{file.doc} {comments.version} {file.comments.version} {isOnline} {canWrite} {isTouch}"
  let count := comments.countIn file.doc file.comments
  let others := if elsewhere.isEmpty then #[] else #[(div #[cls "elsewhere"] (#[textIn "h3" #[] "In other files"] ++
    elsewhere.map fun (doc, path, count) =>
      (button #[title path, onClick (tell (.openFile doc))] #[
        fileName path "grow", textIn "span" #[cls "muted"] (toString count)]).keyed doc)).keyed "elsewhere"]
  node "section" #[classes [("pane", true), ("comments", true), ("shown", isShown)], label "Comments", .style "width" s!"{width}px"] #[
    div #[cls "heading"] #[
      textIn "h2" #[cls "title"] (if comments.showsDone then "Comments that are done"
        else if file.comments.suggestions = 0 then "Comments" else "Comments and suggestions"),
      textIn "span" #[cls "muted grow", aria "live" "polite"] (if comments.showsDone || count = 0 then "" else toString count),
      iconButton (if comments.showsDone then "Show those that are not done" else "Show those that are done") Icon.check
        (tell .toggleDone) (isOn := comments.showsDone),
      iconButton "Close" Icon.close (tell .toggle)],
    div #[cls "side-part"] (#[lastingNode "div" version fun _ =>
      (#[cls "cards"], comments.cards file isOnline canWrite isMac isTouch tell)] ++ others)]

/-- The buttons over the source: one that lists the comments and suggestions and tells how many there are, and one that starts a
comment. -/
def tools (comments : Comments) (file : OpenFile) (isMac : Bool) (tell : Msg → μ) : Array (Html μ) :=
  let count := comments.countIn file.doc file.comments
  let what := if file.comments.suggestions = 0 then "comments" else "comments and suggestions"
  let name := if count = 0 then s!"Show or hide the {what}" else s!"Show or hide the {what}, {count} on this file"
  let number := if count = 0 then #[] else #[textIn "span" #[cls "number"] (toString count)]
  #[button #[classes [("action", true), ("only", true), ("counted", count > 0), ("on", comments.isOpen)], title name, label name,
      onClick (tell .toggle)] (#[Icon.comment] ++ number),
    iconButton s!"Comment on what is selected ({Keys.written isMac "M" (alt := true)})" Icon.newComment (tell .start)
      (kind := "only new-comment")]

/-- The comment or the suggestion at the caret, in the line below the source. Screen readers say it as soon as the caret comes to it.
Others see it only if the list does not show. -/
def atCaret (comments : Comments) (file : OpenFile) (isMac : Bool) (tell : Msg → μ) : Html μ :=
  let isListed := comments.isOpen
  let part (kind name : String) (message : Msg) (content : Array (Html μ)) : Html μ :=
    button #[classes [("action", true), (kind, true), ("listed", isListed)], tabIndex (if isListed then -1 else 0),
      title name, onClick (tell message)] content
  let shown (words name : String) (icon : Html μ) : Html μ := part "said-here" name .visit #[icon, textIn "span" #[cls "cut"] words]
  let content := match comments.chosen with
    | none => #[]
    | some (.comment comment) => (file.comments.now? comments.user comment comments.all[comment]?).toArray.map fun comment =>
      shown (inOneLine comment) "Show this comment" Icon.comment
    | some (.suggestion suggestion) => match file.suggestion? suggestion with
      | none => #[]
      | some proposal =>
        #[shown (proposal.sentence file.editor.sheet.buffer comments.user) "Show this suggestion" Icon.pencil] ++
          comments.deciding suggestion fun name icon isAccepted =>
            let key := Keys.written isMac "⏎" (shift := !isAccepted) (alt := true)
            part "only" s!"{name} ({key})" (.decide suggestion isAccepted) #[icon]
  div #[cls "grow", aria "live" "polite"] content

/-- What the person has to decide about, over the page. `comment?` finds the comment that something is about. -/
def overlay (comments : Comments) (comment? : CommentId → Option Comment) (tell : Msg → μ) : Array (Html μ) :=
  comments.withdrawing.toArray.map fun (comment, remark) =>
    let remarks := ((comment? comment).map (·.remarks)).getD []
    let isWhole := remarks.head?.any (·.id == remark)
    let (name, more) := if !isWhole then ("Delete this answer?", "")
      else ("Delete this comment?", if remarks.length > 1 then "All answers go with it. " else "")
    (question name s!"{more}This cannot be undone." ("Keep it", tell .keep) ("Delete", tell .withdraw)).keyed "deleting comment"

/-- What the person gets back because nobody else can see it. -/
def asides (comments : Comments) (keepFocus : μ) (tell : Msg → μ) : Array (Html μ) :=
  comments.returned.head?.toArray.map fun { text := said, reason } =>
    (aside "Nobody else can see what you wrote" keepFocus #[
      textIn "p" #[] reason,
      textIn "p" #[cls "returned", .attribute "dir" "auto"] said,
      div #[cls "choices"] #[
        textButton "plain" "Discard it" (tell (.letGo false)),
        button #[cls "action main", .known returnedName, onClick (tell (.letGo true))] #[.text "Copy it"]]]).keyed "returned"

end Comments

end Web

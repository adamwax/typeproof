import Std.Data.HashSet
import Collab.Message
import Collab.Op.Lemmas

/-!
What people suggest to change in a file. The text is always as it would be with all of that: what somebody suggests to add is
in it already, and what somebody suggests to delete is only in the review.
-/

namespace Collab

namespace Part

/-- How many characters of the text it takes up. -/
def length : Part → Nat
  | .here count _ => count
  | .struck .. => 0

def isStruck : Part → Bool
  | .here .. => false
  | .struck .. => true

/-- What people suggest with it. -/
def suggestions : Part → List Suggestion
  | .here _ added => added.toList
  | .struck _ suggestion added => suggestion :: added.toList

/-- The same part at the time when the server confirms it. Until then, nobody knows when a suggestion was made. -/
def confirm (time : Time) : Part → Part
  | .here count added => .here count (added.map now)
  | .struck words suggestion added => .struck words (now suggestion) (added.map now)
where
  now (suggestion : Suggestion) : Suggestion := if suggestion.time = 0 then { suggestion with time } else suggestion

/-- What somebody suggests with it, if they do. -/
def suggestedBy? (author : UserId) : Part → Option Suggestion
  | .here _ added => added.filter (·.id.author == author)
  | .struck _ suggestion added =>
    if suggestion.id.author == author then some suggestion else added.filter (·.id.author == author)

end Part

namespace Review

/-- How many parts a review can have before nobody can suggest anything more. Every edit goes through all of them. -/
def most : Nat := 20000

/-! ### Putting parts together -/

/-- Whether two parts belong to the same suggestion, or both to none. -/
def isSame (left right : Option Suggestion) : Bool := left.map (·.id) == right.map (·.id)

def later (left right : Suggestion) : Suggestion := if left.time < right.time then right else left

def latest : Option Suggestion → Option Suggestion → Option Suggestion
  | some left, some right => some (later left right)
  | left, _ => left

/-- Puts a part after others, the last of which comes first. If it belongs to that one, they become one part. -/
def join (done : Review) (part : Part) : Review :=
  match part, done with
  | .here count added, .here before added' :: rest =>
    if isSame added' added then .here (before + count) (latest added' added) :: rest else part :: done
  | .struck words suggestion added, .struck before suggestion' added' :: rest =>
    if suggestion'.id == suggestion.id && isSame added' added then
      .struck (before ++ words) (later suggestion' suggestion) (latest added' added) :: rest
    else part :: done
  | _, _ => part :: done

/-- The same for any part. What a suggestion deletes goes before what it adds in the same place. -/
def push (done : Review) (part : Part) : Review :=
  match part, done with
  | .here 0 _, _ => done
  | .struck "" _ _, _ => done
  | .struck words suggestion added, .here count (some own) :: rest =>
    if own.id == suggestion.id then .here count (some own) :: join rest (.struck words suggestion added)
    else part :: done
  | _, _ => join done part

/-- The review with these parts, the last of which comes first, and then the `rest`. -/
def finish : (done rest : Review) → Review
  | .here _ none :: done, [] => done.reverse
  | done, [] => done.reverse
  | done, part :: rest => (push done part).reverseAux rest

/-- Moves what is about the next `count` characters from `rest` to `done`. What is struck out right after them stays. -/
def skip : (count : Nat) → (done rest : Review) → Review × Review
  | 0, done, rest => (done, rest)
  | count, done, [] => (push done (.here count none), [])
  | count, done, .here size added :: rest =>
    if size ≤ count then skip (count - size) (push done (.here size added)) rest
    else (push done (.here count added), .here (size - count) added :: rest)
  | count, done, part :: rest => skip count (push done part) rest

/-! ### What an edit does to them -/

/-- A place where an edit puts some characters in place of others. -/
structure Place where
  /-- What comes before it, the last part first. -/
  done : Review
  /-- What is struck out right before the characters that go. -/
  front : Review
  /-- What there is about those that go. -/
  middle : Review
  /-- What is struck out right after them. -/
  back : Review
  /-- What comes after it. -/
  rest : Review
  /-- The text that is kept before it. -/
  passed : Text
  gone : Text
  /-- The text after it. -/
  ahead : Text
  come : String
  /-- What there was about those that come, if the edit brings them back, and what was struck out before and between them. -/
  brings : Review
  /-- What was struck out right behind them then. -/
  behind : Review
  /-- How many places come before it. -/
  index : Nat

/-- Whether words are struck out for what is added right before a place, which has `done` before it. `push` puts them in front of
that. -/
def isBound (done : Review) (part : Part) : Bool :=
  match done, part with
  | .here _ (some own) :: _, .struck _ suggestion _ => suggestion.id == own.id
  | _, _ => false

/-- What `push` has put there. -/
def bound (done : Review) : Review := done.tail.takeWhile (isBound done)

/-- Whether a character belongs to a word. -/
def isLetter (c : Char) : Bool := c.isAlphanum || 128 ≤ c.val

/-- Where new characters go among those that are struck out at the same place: after them, unless they go on with the word
before them. -/
def Place.seat (place : Place) (struck : Review) : Nat :=
  if struck.isEmpty then 0 else
  let last := (place.passed.split (place.passed.length - 1)).2.toString.any isLetter
  let next := (place.ahead.split 1).1.toString.any isLetter
  let goesOn := last && place.come.front?.any isLetter && !next
  if goesOn then (struck.takeWhile (isBound place.done)).length else struck.length

/-- Puts something among the parts that are struck out at one place. -/
def sit (struck : Review) (seat : Nat) (come : Review) : Review :=
  struck.take seat ++ come ++ struck.drop seat

/-- What comes before some words and what comes after them. -/
def around? (words all : String) : Option (String × String) :=
  match all.splitOn words with
  | front :: rest =>
    let back := words.intercalate rest
    if front ++ words ++ back = all then some (front, back) else none
  | [] => none

/-- Finds words that are struck out with a suggestion that `isIt`. Returns what comes before them, that suggestion with what there
was about them, and what comes after them. -/
def findStruck? (isIt : Suggestion → Bool) (words : String) (added : Option Suggestion) (struck : Review) :
    Option (Review × (Suggestion × Option Suggestion) × Review) :=
  go struck []
where
  go : Review → Review → Option (Review × (Suggestion × Option Suggestion) × Review)
    | [], _ => none
    | part :: rest, done =>
      match part with
      | .struck all suggestion added' =>
        match if isIt suggestion && isSame added' added then around? words all else none with
        | some (front, back) =>
          some ((.struck front suggestion added' :: done).reverse, (suggestion, added'), .struck back suggestion added' :: rest)
        | none => go rest (part :: done)
      | _ => go rest (part :: done)

/-- Finds words that are struck out with this suggestion, or else with another one of its author. -/
def findAgain? (suggestion : Suggestion) (words : String) (added : Option Suggestion) (struck : Review) :
    Option (Review × (Suggestion × Option Suggestion) × Review) :=
  findStruck? (·.id == suggestion.id) words added struck <|> findStruck? (·.id.author == suggestion.id.author) words added struck

/-- Whether nothing was struck out there with a suggestion when the edit that this one takes back was made. -/
def Place.isNew (place : Place) (suggestion : Suggestion) : Bool :=
  (place.brings ++ place.behind).all fun
    | .struck _ other _ => other.id != suggestion.id
    | .here .. => true

/-- Cuts what somebody brings back where one suggestion ends and another one starts by now. They can have struck out words together
that they strike out one after the other later. -/
def align (mine : Suggestion) (isNew : Suggestion → Bool) : (brings : Review) → (come : String) → (struck : Review) → Review
  | [], _, _ => []
  | part@(.struck words suggestion added) :: brings, come, struck =>
    let struck := match findAgain? suggestion words added struck with
      | some (_, _, back) => back
      | none => struck
    part :: align mine isNew brings come struck
  | part@(.here count added) :: brings, come, struck =>
    let (these, come) := Op.cut come count
    match findAgain? mine these added struck with
    | some (_, _, back) => part :: align mine isNew brings come back
    | none => match cut? added these.toList struck with
      | some (parts, back) => parts ++ align mine isNew brings come back
      | none => part :: align mine isNew brings come struck
where
  /-- Whether they have struck out some words, or somebody else has struck out what they have suggested to add. -/
  isIt (added : Option Suggestion) (suggestion : Suggestion) (added' : Option Suggestion) : Bool :=
    let isTheirs (suggestion : Suggestion) : Bool := suggestion.id.author == mine.id.author
    isSame added' added && (isTheirs suggestion || added.any isTheirs && isNew suggestion)
  /-- Finds where some characters start. -/
  cut? (added : Option Suggestion) (these : List Char) : Review → Option (Review × Review)
    | [] => none
    | .struck words suggestion added' :: rest =>
      let all := words.toList
      match if isIt added suggestion added' then overlap all these else 0 with
      | 0 => cut? added these rest
      | count + 1 =>
        let front := String.ofList (all.take (all.length - (count + 1)))
        let found := (goOn? added (these.drop (count + 1)) rest).map fun (parts, back) =>
          ((if front.isEmpty then [] else [.struck front suggestion added']) ++ .here (count + 1) added :: parts, back)
        found <|> cut? added these rest
    | .here .. :: rest => cut? added these rest
  /-- Finds the rest of them after that. -/
  goOn? (added : Option Suggestion) : List Char → Review → Option (Review × Review)
    | [], rest => some ([], rest)
    | _, [] => none
    | these, .struck words suggestion added' :: rest =>
      let all := words.toList
      if isIt added suggestion added' && these.isPrefixOf all then
        some ([.here these.length added], .struck (String.ofList (all.drop these.length)) suggestion added' :: rest)
      else if isIt added suggestion added' && all.isPrefixOf these then
        (goOn? added (these.drop all.length) rest).map fun (parts, back) => (.here all.length added :: parts, back)
      else goOn? added these rest
    | these, .here .. :: rest => goOn? added these rest
  /-- How many characters at the end of some words `these` start with. -/
  overlap : List Char → (these : List Char) → Nat
    | [], _ => 0
    | words@(_ :: rest), these => if words.isPrefixOf these then words.length else overlap rest these

/-- What there is about characters that come to a place, among what is `struck` out there now. If they come back, what was struck out
around them before tells where they go. If nothing of that is there, or if they are new, they go to the `seat`.

An edit for good brings back what there was about them. If it only suggests something, which is `mine`, words that its author had
struck out are a part of the text again. What they have suggested to add is there again, even if somebody else has struck it out since.
All others are something new that they suggest. -/
def comeBack (mine? : Option Suggestion) (place : Place) (struck : Review) (seat : Nat) : Review :=
  let brings := mine?.elim place.brings fun mine => align mine place.isNew place.brings place.come struck
  go brings place.come struck [] (place.behind.any isThere)
where
  isThere : Part → Bool
    | .struck words suggestion added => (findAgain? suggestion words added struck).isSome
    | .here .. => false
  /-- `isKnown` says whether something has told where the characters go. -/
  go : Review → String → Review → Review → (isKnown : Bool) → Review
    | [], come, struck, done, isKnown =>
      let done := .here come.length mine? :: done
      if isKnown then done.reverseAux struck else sit struck seat done.reverse
    | .here count added :: brings, come, struck, done, isKnown =>
      let (these, come) := Op.cut come count
      match mine? with
      | none => go brings come struck (.here these.length added :: done) isKnown
      | some mine =>
        match added.filter (·.id.author == mine.id.author) with
        | some own =>
          let again := .here these.length (some { own with time := mine.time })
          match findStruck? place.isNew these (some own) struck with
          | some (front, _, back) => go brings come back (again :: front.reverseAux done) true
          | none => go brings come struck (again :: done) isKnown
        | none =>
          match findAgain? mine these added struck with
          | some (front, (_, added), back) => go brings come back (.here these.length added :: front.reverseAux done) true
          | none => go brings come struck (.here these.length (some mine) :: done) isKnown
    | .struck words suggestion added :: brings, come, struck, done, isKnown =>
      match findAgain? suggestion words added struck with
      | some (front, (suggestion, added), back) =>
        go brings come back (.struck words suggestion added :: front.reverseAux done) true
      | none =>
        -- Only an edit for good takes along what is struck out between the characters that it deletes.
        let isGone := mine?.isNone && done.any (!·.isStruck)
        go brings come struck (if isGone then .struck words suggestion added :: done else done) isKnown

/-- Whether one of two parts that are struck out can be what is left of the other. -/
def isPartOf : Part → Part → Bool
  | .struck words suggestion _, .struck words' suggestion' _ =>
    suggestion.id == suggestion'.id && ((around? words words').isSome || (around? words' words).isSome)
  | _, _ => false

/-- Takes something out of what is struck out, or what is left of it. -/
def leave (part : Part) : (struck : Review) → Review
  | [] => []
  | other :: rest =>
    if !isPartOf part other then other :: leave part rest
    else match part, other with
      | .struck words _ _, .struck all suggestion added => match around? words all with
        | some (front, back) => ([front, back].filter (!·.isEmpty)).map (.struck · suggestion added) ++ rest
        | none => rest
      | _, _ => rest

/-- What was struck out at a place before, except for what is there still, `inside` of it and beside it. That is up to an edit which
takes something back, and to all that it `brings` if it does not say where. -/
def Place.missing (place : Place) (brings inside : Review) : Review :=
  let were := if place.come.isEmpty && place.brings.isEmpty then brings else place.brings ++ place.behind
  let are := bound place.done ++ place.front ++ inside ++ place.back
  are.foldl (fun left part => leave part left) (were.filter (·.isStruck))

/-- What there is about a place once somebody has edited it for good. What is struck out between the characters that go is gone with
them, unless they take back an edit that has put those around it. -/
def edited (brings : Review) (place : Place) : Review :=
  let stays := place.missing brings []
  let struck := place.front ++ place.middle.filter (fun part => stays.any (isPartOf part)) ++ place.back
  if place.come.isEmpty then struck else comeBack none place struck (place.seat struck)

/-- The same if they do not know what is struck out between the characters that go. -/
def merged (place : Place) : Review :=
  let struck := place.front ++ place.middle.filter (·.isStruck) ++ place.back
  sit struck (place.seat struck) [.here place.come.length none]

/-- Strikes out some words. Those that somebody strikes out `again` go with the same suggestion of theirs as before. Returns what is
left of that as well. -/
def strikeOut (mine : Suggestion) (added : Option Suggestion) : (again : Review) → (these : String) → Review × Review
  | [], these => ([.struck these mine added], [])
  | part@(.struck words suggestion added') :: again, these =>
    let own := { suggestion with time := mine.time }
    let (first, rest) := Op.cut these words.length
    if suggestion.id.author != mine.id.author || !isSame added' added then
      let (parts, again) := strikeOut mine added again these
      (parts, part :: again)
    else if first == words then
      if rest.isEmpty then ([.struck first own added], again)
      else
        let (parts, again) := strikeOut mine added again rest
        (.struck first own added :: parts, again)
    else match around? these words with
      | some (_, back) => ([.struck these own added], .struck back suggestion added' :: again)
      | none =>
        let (parts, again) := strikeOut mine added again these
        (parts, part :: again)
  | .here .. :: again, these => strikeOut mine added again these

/-- What is left of some characters that somebody suggests to delete. What they have only suggested to add is gone. -/
def strike (mine : Suggestion) (again parts : Review) (words : Text) : Review :=
  go again parts words []
where
  go : Review → Review → Text → Review → Review
    | _, [], _, done => done.reverse
    | again, .here count added :: parts, words, done =>
      let (these, words) := words.split count
      if added.any (·.id.author == mine.id.author) then go again parts words done
      else
        let (struck, again) := strikeOut mine added again these.toString
        go again parts words (struck.reverseAux done)
    | again, part :: parts, words, done => go again parts words (part :: done)

/-- What somebody suggests right before a place, in it, or right after it. If `mine` is there, it is that one. -/
def Place.earlier? (place : Place) (mine : Suggestion) : Option Suggestion :=
  let inside := place.front.dropWhile (isBound place.done) ++ place.middle ++ place.back
  let theirs := (place.done.head?.toList ++ inside ++ place.rest.head?.toList).filterMap (·.suggestedBy? mine.id.author)
  theirs.find? (·.id == mine.id) <|> theirs.head?

/-- Where characters go that somebody suggests to add: right after those that they strike out for them. -/
def Place.ownSeat (place : Place) (mine : Suggestion) (struck : Review) : Nat :=
  let isOwn (part : Part) : Bool := (part.suggestedBy? mine.id.author).any (·.id == mine.id)
  match struck.reverse.findIdx? isOwn with
  | some index => struck.length - index
  | none =>
    if place.done.head?.any isOwn then 0
    else if place.rest.head?.any isOwn then struck.length
    else place.seat struck

/-- What there is about a place where somebody suggests to put some characters in place of others. If it is a suggestion that
`mayJoin` another, it becomes a part of an earlier one of theirs that is there already. -/
def suggested (mine : Suggestion) (areApart mayJoin : Bool) (brings : Review) (place : Place) : Review :=
  let mine := if areApart then { mine with id.name := s!"{mine.id.name}-{place.index}" } else mine
  let mine := { mine with id := ((if mayJoin then place.earlier? mine else none).getD mine).id }
  let again := place.missing brings place.middle
  let struck := place.front ++ strike mine again place.middle place.gone ++ place.back
  if place.come.isEmpty then struck else comeBack (some mine) place struck (place.ownSeat mine struck)

/-- How far an edit is through a review. -/
structure Walk where
  /-- What comes before, the last part first. -/
  done : Review := []
  rest : Review
  passed : Text := default
  ahead : Text
  brings : Review
  index : Nat := 0

namespace Walk

/-- Goes past characters that the edit keeps. -/
def retain (walk : Walk) (count : Nat) : Walk :=
  let (done, rest) := skip count walk.done walk.rest
  let (passed, ahead) := walk.ahead.split count
  { walk with done, rest, passed, ahead }

/-- Puts what somebody strikes out for something that is added right before this place back behind that. `push` has put it in
front, but words that come back can be a part of it. -/
def gather (walk : Walk) : Walk :=
  match walk.done with
  | part :: done =>
    { walk with done := part :: done.dropWhile (isBound walk.done), rest := (bound walk.done).reverse ++ walk.rest }
  | [] => walk

/-- What the edit brings back where so many characters come, what was struck out right behind them, and what it brings back at the
places after that. -/
def brought (walk : Walk) (count : Nat) : Review × Review × Review :=
  if walk.brings.isEmpty then ([], [], [])
  else if count == 0 then
    match walk.brings.span (·.isStruck) with
    | (struck, .here 0 none :: left) => (struck, [], left)
    | (struck, []) => (struck, [], [])
    | _ => ([], [], walk.brings)
  else
    let (comes, rest) := skip count [] (next walk.brings walk.brings)
    let left := match rest.dropWhile (·.isStruck) with
      | .here 0 none :: left => left
      | left => left
    (comes.reverse, rest.takeWhile (·.isStruck), left)
where
  /-- Goes past the places where nothing comes. -/
  next (start : Review) : Review → Review
    | .here 0 none :: rest => next rest rest
    | .struck .. :: rest => next start rest
    | _ => start

/-- Puts characters in place of the next ones. -/
def put (walk : Walk) (rule : Place → Review) (gone : Nat) (come : String) : Walk :=
  let front := walk.rest.takeWhile (·.isStruck)
  let (middle, rest) := skip gone [] (walk.rest.dropWhile (·.isStruck))
  let back := if gone == 0 then [] else rest.takeWhile (·.isStruck)
  let rest := if gone == 0 then rest else rest.dropWhile (·.isStruck)
  let (words, ahead) := walk.ahead.split gone
  let (comes, behind, brings) := walk.brought come.length
  let parts := rule {
    walk with front, middle := middle.reverse, back, rest, ahead, gone := words, come, brings := comes, behind }
  { done := parts.foldl push walk.done, rest, ahead, brings, index := walk.index + 1 }

/-- The same, unless there is nothing to do. -/
def replace (walk : Walk) (rule : Place → Review) (gone : Nat) (come : String) : Walk :=
  if gone == 0 && come.isEmpty then walk
  else if come.isEmpty || walk.brings.isEmpty then walk.put rule gone come
  else walk.gather.put rule gone come

end Walk

/-- The review of a text after an edit of it. -/
def follow (rule : Place → Review) (op : Op) (brings : Review) (review : Review) (text : Text) : Review :=
  go op 0 "" { rest := review, ahead := text, brings }
where
  go : Op → (gone : Nat) → (come : String) → Walk → Review
    | [], gone, come, walk =>
      let walk := walk.replace rule gone come
      finish walk.done walk.rest
    | .retain count :: op, gone, come, walk => go op 0 "" ((walk.replace rule gone come).retain count)
    | .insert text :: op, gone, come, walk => go op gone (come ++ text) walk
    | .delete count :: op, gone, come, walk => go op (gone + count) come walk

/-- What there was about all characters that an edit deletes, and what was struck out before, between and behind them, or where it puts
something. An empty part is between two places. Whoever takes the edit back `brings` that with them. -/
def taken (review : Review) (op : Op) : Review :=
  ((go op [] review none false).getD []).reverse
where
  /-- `isOpen` says whether the last step has changed something. -/
  go : Op → (passed rest : Review) → (done : Option Review) → (isOpen : Bool) → Option Review
    | [], _, rest, done, isOpen => close rest done isOpen
    | .retain count :: op, passed, rest, done, isOpen =>
      let (passed, next) := skip count passed rest
      go op passed next (close rest done isOpen) false
    | .insert _ :: op, passed, rest, done, isOpen => go op passed rest (start passed done isOpen) true
    | .delete count :: op, passed, rest, done, isOpen =>
      let (gone, next) := skip count [] rest
      go op (skip count passed rest).1 next (gone ++ start passed done isOpen) true
  start (passed : Review) : (done : Option Review) → (isOpen : Bool) → Review
    | none, _ => bound passed
    | some done, true => done
    | some done, false => bound passed ++ .here 0 none :: done
  close (rest : Review) (done : Option Review) (isOpen : Bool) : Option Review :=
    if isOpen then done.map (rest.takeWhile (·.isStruck)).reverseAux else done

/-- Whether an edit changes one place at most. -/
def isAtOnePlace (op : Op) : Bool :=
  let isKept : Step → Bool | .retain _ => true | _ => false
  ((op.dropWhile isKept).dropWhile (!isKept ·)).all isKept

/-! ### Accepting and rejecting -/

/-- What people still suggest once some of it is accepted. The text already has that. -/
def accept (which : SuggestionId → Bool) (review : Review) : Review :=
  finish (review.foldl settle []) []
where
  isOpen (suggestion : Suggestion) : Bool := !which suggestion.id
  settle (done : Review) : Part → Review
    | .here count added => push done (.here count (added.filter isOpen))
    | .struck words suggestion added =>
      if isOpen suggestion then push done (.struck words suggestion (added.filter isOpen)) else done

/-- The edit that takes some suggestions out of the text again, and what people still suggest then. -/
def reject (which : SuggestionId → Bool) (review : Review) : Op × Review :=
  let (op, done) := review.foldl settle ([], [])
  (op.reverse, finish done [])
where
  isOut (suggestion : Suggestion) : Bool := which suggestion.id
  settle : Op × Review → Part → Op × Review
    | (op, done), .here count added =>
      if added.any isOut then (Op.push op (.delete count), done)
      else (Op.push op (.retain count), push done (.here count added))
    | (op, done), .struck words suggestion added =>
      if added.any isOut then (op, done)
      else if isOut suggestion then (Op.push op (.insert words), push done (.here words.length added))
      else (op, push done (.struck words suggestion added))

/-- How many characters the next part is about, if it is about any. -/
def ahead? : Review → Option Nat
  | .here count _ :: _ => some count
  | _ => none

/-- What there is about the next `count` characters, of which no part is about fewer, and about the rest. -/
def next (count : Nat) : Review → Option Suggestion × Review
  | .here size added :: rest => (added, if size ≤ count then rest else .here (size - count) added :: rest)
  | review => (none, review)

theorem length_next (count : Nat) (review : Review) :
    (next count review).2.length + (if ahead? review = some count then 1 else 0) ≤ review.length := by
  unfold next ahead?
  split
  · dsimp only
    split <;> split <;> simp_all
  · simp

/-- What is struck out at a place once somebody has taken a decision back. For each suggestion, that is what was there before the
decision, unless something else has happened to it since. -/
def mergeStruck (old decided now : Review) : Review :=
  let said : Part → Option (SuggestionId × String × Option SuggestionId)
    | .struck words suggestion added => some (suggestion.id, words, added.map (·.id))
    | .here .. => none
  let (before, after) := (decided.filterMap said, now.filterMap said)
  if before == after then old
  else
    let hasChanged : Part → Bool
      | .struck _ { id, .. } _ => before.filter (·.1 == id) != after.filter (·.1 == id)
      | .here .. => false
    old.filter (!hasChanged ·) ++ now.filter hasChanged

/-- What people suggest once somebody takes back that some of it was accepted or rejected. `old` is what they suggested before that,
`decided` what was left right after it, and `now` what they suggest by now. All three are about the text that there is then. -/
def putBack (which : SuggestionId → Bool) (old decided now : Review) : Review :=
  go old decided now []
where
  go (old decided now done : Review) : Review :=
    let struck (review : Review) : Review := review.takeWhile (·.isStruck)
    let rest (review : Review) : Review := review.dropWhile (·.isStruck)
    let done := (mergeStruck (struck old) (struck decided) (struck now)).foldl push done
    match _least : ([ahead? (rest old), ahead? (rest decided), ahead? (rest now)].filterMap id).min? with
    | none => finish done []
    | some count =>
      let (added, _) := next count (rest old)
      let (added', _) := next count (rest now)
      go (next count (rest old)).2 (next count (rest decided)).2 (next count (rest now)).2
        (push done (.here count (added' <|> added.filter (which ·.id))))
  termination_by old.length + decided.length + now.length
  decreasing_by
    have mem := List.min?_mem _least
    have shorter (review : Review) : (review.dropWhile (·.isStruck)).length ≤ review.length := (List.dropWhile_sublist _).length_le
    have := shorter old
    have := shorter decided
    have := shorter now
    have := length_next count (old.dropWhile (·.isStruck))
    have := length_next count (decided.dropWhile (·.isStruck))
    have := length_next count (now.dropWhile (·.isStruck))
    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id, exists_eq_right] at mem
    grind

/-- What an edit brings back first if what it suggests must not become a part of an earlier suggestion, because the server still has to
accept or reject that. -/
def apart : Part := .here 0 (some { id := default, time := 0 })

/-- What people suggest about a text once somebody has edited it. The logs on the disk are read by the same rules, so another rule
also changes what people have suggested before. -/
def after (review : Review) (effect : Effect) (author : UserId) (time : Time) (op : Op) (text : Text) : Review :=
  match effect with
  | .made (.edit brings) =>
    if review.isEmpty && brings.isEmpty then [] else
    let brings := brings.map (·.confirm time)
    follow (edited brings) op brings review text
  | .made (.suggest name areApart brings) =>
    let mayJoin := brings.head? != some apart && (areApart || isAtOnePlace op)
    let brings := brings.filter (· != apart)
    follow (suggested { id := { author, name }, time } areApart mayJoin brings) op brings review text
  | .merged => if review.isEmpty then [] else follow merged op [] review text
  | .accepted which =>
    let which := Std.HashSet.ofList which
    accept which.contains review
  | .rejected which =>
    let which := Std.HashSet.ofList which
    (reject which.contains review).2
  | .reopened review | .restored review => review

/-- Names what people suggest, some of it more than once. -/
def ids (review : Review) : List SuggestionId := (review.flatMap Part.suggestions).map (·.id)

/-! ### What a review means -/

/-- The text without anything that people suggest: what they want to add is not in it, and what they want to delete is. -/
def before : Review → List Char → List Char
  | [], text => text
  | .here count added :: parts, text => (if added.isNone then text.take count else []) ++ before parts (text.drop count)
  | .struck words _ added :: parts, text => (if added.isNone then words.toList else []) ++ before parts text

/-- How many characters of the text the parts take up. -/
def extent (review : Review) : Nat := (review.map Part.length).sum

end Review

end Collab

import Collab.Network.Converges

/-!
Deliveries come to an end. Each one brings the server closer to being done with a client, or leaves
that as it is and one message fewer on its way.
-/

namespace Collab

variable {id : DocId} {server after : Document} {session : SessionId} {entry : Entry}

instance {entries : List Entry} : Decidable (Foreign session entries) :=
  inferInstanceAs (Decidable (∀ entry ∈ entries, entry.origin.session ≠ session))

instance {message : ClientMessage} : Decidable (Known server session message) := by
  unfold Known
  split <;> infer_instance

/-- Edits that are waiting for an earlier one to be acknowledged. -/
def Client.held (file : Client) : Nat := file.pending.length - 1

/-- How many edits the server has yet to accept from a client. -/
def Client.due (file : Client) (server : Document) (session : SessionId) : Nat :=
  file.held + if file.pending.sent.isSome ∧ Foreign session (server.since file.revision) then 1 else 0

/-- An edit that a client has to send again counts as two messages. The server lacks it, and nothing on its way brings it. -/
def Client.unsent (file : Client) (server : Document) (session : SessionId) (outbox : List ClientMessage) : Nat :=
  if file.pending.sent.isSome ∧ Foreign session (server.since file.revision) ∧
    ∀ message ∈ outbox, Known server session message then 2 else 0

namespace Peer

/-- What the server has yet to do for a client that stays online: open the file, and accept edits. -/
def due (peer : Peer) (server : Document) : Nat :=
  match peer.connection with
  | some live =>
    (if live.subscribed then 0 else 1) + (peer.client.map (·.due server peer.session)).getD 0
  | none => 0

/-- The messages on their way, and those that are held back until one of these arrives or the client sends an edit again. -/
def waiting (peer : Peer) (server : Document) : Nat :=
  match peer.connection with
  | some live =>
    live.outbox.length + live.inbox.length +
      (peer.client.map fun file => file.held + file.unsent server peer.session live.outbox).getD 0
  | none => 0

end Peer

/-- A message brings the edit that the server lacks. -/
theorem Client.unsent_eq_zero {file : Client} {message : ClientMessage} {outbox : List ClientMessage}
    (mem : message ∈ outbox) (new : ¬Known server session message) : file.unsent server session outbox = 0 :=
  ite_eq_right fun ⟨_, _, known⟩ => new (known message mem)

theorem Client.unsent_known {file : Client} {message : ClientMessage} {outbox : List ClientMessage}
    (known : Known server session message) :
    file.unsent server session (message :: outbox) = file.unsent server session outbox := by
  simp [unsent, known]

theorem Client.due_accept (file : Client) (accepted : server.accept entry = some after)
    (seen : file.revision ≤ server.revision) :
    file.due after session ≤ file.due server session := by
  unfold due
  rw [Document.since_accept accepted seen]
  simp only [foreign_append]
  split <;> split <;> simp_all

theorem Client.due_answers {file : Client} (accepted : server.accept entry = some after)
    (seen : file.revision ≤ server.revision) (answers : Answers server session (some file) entry) :
    file.due after session < file.due server session := by
  obtain ⟨_, sent, eq, waits, foreign, own, _⟩ := answers
  obtain rfl := Option.some.inj eq
  unfold due
  rw [Document.since_accept accepted seen]
  simp [waits, foreign, own]

/-- A message from the server leaves what a client owes as it is. An acknowledgement may set off an edit. -/
theorem Linked.receive_due {subscribed : Bool} {outbox : List ClientMessage} {message : ServerMessage}
    {inbox : List ServerMessage} {late : List ClientMessage} {file : Client} {update : Update}
    (linked : Linked id server session (some file)
      (some { subscribed, outbox, inbox := message :: inbox }) late)
    (received : file.receive message = some update) :
    update.client.due server session = file.due server session ∧
      update.client.held + update.send.toList.length = file.held ∧
      update.client.unsent server session (outbox ++ update.send.toList) = file.unsent server session outbox := by
  have connected := linked.connected rfl
  generalize eq : ({ subscribed, outbox, inbox := message :: inbox } : Connection) = live at connected
  cases connected with
  | resuming => injection eq; contradiction
  | listening _ heard =>
    injection eq with _ _ hi
    subst hi
    obtain ⟨rfl, here, _, _, unheard⟩ := linked.follows rfl
    by_cases postponed : message = .postponed (some file.doc)
    · subst postponed
      obtain rfl := Option.some.inj received
      simp [Client.postpone, Client.due, Client.held, Client.unsent]
    cases since : server.since file.revision with
    | nil => simp [news_cons postponed, Document.catchUp, since] at heard
    | cons entry rest =>
      obtain ⟨next, _, _, rest_eq⟩ := here.next since
      rw [news_cons postponed, Document.catchUp_next since rest_eq] at heard
      obtain ⟨rfl, _⟩ := List.cons.inj heard
      rw [since] at unheard
      obtain ⟨doc, user, revision, base, pending, isPostponed, text, review⟩ := file
      simp only at since rest_eq unheard received ⊢
      by_cases own : entry.origin.session = session
      · have ha : Foreign session rest := by
          rcases unheard with foreign | ⟨_, _, before, mine, later, split, _, _, hb, ha⟩
          · exact absurd own (foreign_cons.1 foreign).1
          · cases before with
            | cons first before =>
              obtain ⟨rfl, _⟩ := List.cons.inj split
              exact absurd own (foreign_cons.1 hb).1
            | nil =>
              obtain ⟨_, rfl⟩ := List.cons.inj split
              exact ha
        rw [Entry.announce_own own] at received
        cases pending with
        | nil => simp [Client.receive, Client.acknowledge] at received
        | cons sent pending =>
          simp only [Client.receive, Client.acknowledge, ↓reduceIte] at received
          obtain ⟨next, _, rfl⟩ := Option.map_eq_some_iff.1 received
          cases pending with
          | nil => simp [Client.due, Client.held, Client.unsent, Pending.sent, since, own]
          | cons edit pending =>
            refine ⟨by simp [Client.due, Client.held, Pending.sent, since, rest_eq, own, ha],
              by simp [Client.held, Pending.sent], ?_⟩
            rw [Client.unsent_eq_zero (message := .submit doc (revision + 1) edit) (by simp [Pending.sent])
              (by simp [Known, rest_eq, ha])]
            simp [Client.unsent, since, own]
      · rw [Entry.announce_other own] at received
        simp only [Client.receive, Client.integrate, ↓reduceIte] at received
        obtain ⟨next, _, received⟩ := Option.bind_eq_some_iff.1 received
        obtain ⟨text, _, rfl⟩ := Option.map_eq_some_iff.1 received
        have sent := Pending.sent_integrate pending entry.op
        have length := Pending.length_integrate pending entry.op
        simp [Client.due, Client.held, Client.unsent, sent, length, since, rest_eq, own]

/-- A connection asks for the file once, with its first message. -/
theorem Linked.unsubscribed {subscribed : Bool} {client : Option Client} {message : ClientMessage}
    {outbox : List ClientMessage} {inbox : List ServerMessage} {late : List ClientMessage}
    (linked : Linked id server session client
      (some { subscribed, outbox := message :: outbox, inbox }) late)
    (subscribes : message.subscribes = true) : subscribed = false := by
  have connected := linked.connected rfl
  generalize eq : ({ subscribed, outbox := message :: outbox, inbox } : Connection) = live
    at connected
  cases connected with
  | opening | resuming => injection eq
  | loading => injection eq; contradiction
  | @listening _ edits =>
    injection eq with _ ho _
    cases edits with
    | nil => contradiction
    | cons edit edits =>
      obtain ⟨rfl, _⟩ := List.cons.inj ho
      contradiction

theorem Peer.due_hear (peer : Peer) (id : DocId) (revision : Revision) (entry : Entry) :
    (peer.hear id revision entry).due server = peer.due server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  cases connection with
  | none => rfl
  | some live =>
    obtain ⟨subscribed, outbox, inbox⟩ := live
    cases subscribed <;> rfl

/-- A message from the server leaves what is due as it is, and there is one fewer on its way. -/
theorem Peer.Linked.receive_due {peer next : Peer} {live : Connection} (linked : peer.Linked id server)
    (online : peer.connection = some live) (sent : live.inbox ≠ [])
    (received : peer.receive = some next) :
    next.due server = peer.due server ∧ next.waiting server < peer.waiting server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  obtain ⟨subscribed, outbox, inbox⟩ := live
  obtain rfl : connection = _ := online
  cases inbox with
  | nil => contradiction
  | cons message inbox =>
    cases client with
    | none =>
      cases message <;> simp [Peer.receive] at received
      subst received
      simp [Peer.due, Peer.waiting, Client.due, Client.held, Client.unsent, Pending.sent]
    | some file =>
      simp only [Peer.receive] at received
      obtain ⟨update, handled, rfl⟩ := Option.map_eq_some_iff.1 received
      have ⟨due, held, unsent⟩ : update.client.due server session = file.due server session ∧ _ :=
        Collab.Linked.receive_due linked handled
      simp [Peer.due, Peer.waiting, Peer.send, Connection.send, due, unsent]
      omega

theorem Peer.Linked.due_accept {peer : Peer} (linked : peer.Linked id server)
    (accepted : server.accept entry = some after) : peer.due after ≤ peer.due server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  cases connection with
  | none => exact Nat.le_refl _
  | some live =>
    cases client with
    | none => exact Nat.le_refl _
    | some file =>
      exact Nat.add_le_add_left (file.due_accept accepted (linked.follows rfl).here.last) _

theorem sum_le {before after : List Peer} {f g : Peer → Nat} (length : after.length = before.length)
    (le : ∀ (index : Nat) (old new : Peer), before[index]? = some old → after[index]? = some new →
      g new ≤ f old) : (after.map g).sum ≤ (before.map f).sum := by
  induction before generalizing after with
  | nil => simp [List.length_eq_zero_iff.1 length]
  | cons old before ih =>
    cases after with
    | nil => contradiction
    | cons new after =>
      have first := le 0 old new rfl rfl
      have rest := ih (Nat.succ.inj length) fun index old new => le (index + 1) old new
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sum_lt {before after : List Peer} {f g : Peer → Nat} (length : after.length = before.length)
    (le : ∀ (index : Nat) (old new : Peer), before[index]? = some old → after[index]? = some new →
      g new ≤ f old) {place : Nat} {old new : Peer} (there : before[place]? = some old)
    (here : after[place]? = some new) (less : g new < f old) :
    (after.map g).sum < (before.map f).sum := by
  induction before generalizing after place with
  | nil => simp at there
  | cons first before ih =>
    cases after with
    | nil => contradiction
    | cons last after =>
      have head := le 0 first last rfl rfl
      have rest index old new := le (index + 1) old new
      have rests := sum_le (Nat.succ.inj length) rest
      simp only [List.map_cons, List.sum_cons]
      cases place with
      | zero =>
        obtain rfl := Option.some.inj there
        obtain rfl := Option.some.inj here
        omega
      | succ place =>
        have := ih (Nat.succ.inj length) rest there here
        omega

namespace Network

def due (network : Network) : Nat :=
  (network.peers.map (·.due network.server)).sum

def waiting (network : Network) : Nat :=
  (network.peers.map (·.waiting network.server)).sum

/--
One message arrives: the oldest that is on its way in one direction of a connection. The server has room for it. Or a
client with no message on its way sends an edit again that the server had no room for before.
-/
inductive Delivers (before after : Network) : Prop
  | sendAgain {index : Nat} {peer : Peer} {live : Connection} {file : Client}
      (found : before.peers[index]? = some peer) (online : peer.connection = some live)
      (outbox : live.outbox = []) (inbox : live.inbox = []) (open' : peer.client = some file)
      (again : file.sendAgain ≠ none) (sent : before.update index (·.sendAgain) = after)
  | toServer {index : Nat} {time : Time} {peer : Peer} {live : Connection}
      (found : before.peers[index]? = some peer) (online : peer.connection = some live)
      (sent : live.outbox ≠ []) (delivered : before.toServer index time true = some after)
  | toClient {index : Nat} {peer : Peer} {live : Connection}
      (found : before.peers[index]? = some peer) (online : peer.connection = some live)
      (sent : live.inbox ≠ []) (delivered : before.toClient index = some after)

/-- What one client gains in a delivery makes the whole network come closer to an end. -/
theorem closer {before after : Network} {index : Nat} {old new : Peer}
    (found : before.peers[index]? = some old) (now : after.peers[index]? = some new)
    (length : after.peers.length = before.peers.length)
    (others : ∀ (place : Nat) (x y : Peer), place ≠ index → before.peers[place]? = some x →
      after.peers[place]? = some y → y.due after.server ≤ x.due before.server)
    (due : new.due after.server ≤ old.due before.server)
    (less : new.due after.server < old.due before.server ∨
      new.waiting after.server < old.waiting before.server ∧ after.server = before.server ∧
        ∀ (place : Nat), place ≠ index → after.peers[place]? = before.peers[place]?) :
    after.due ≤ before.due ∧ (after.due < before.due ∨ after.waiting < before.waiting) := by
  have all (place : Nat) (x y : Peer) (there : before.peers[place]? = some x)
      (here : after.peers[place]? = some y) : y.due after.server ≤ x.due before.server := by
    by_cases same : place = index
    · subst same
      obtain rfl := Option.some.inj (found.symm.trans there)
      obtain rfl := Option.some.inj (now.symm.trans here)
      exact due
    · exact others place x y same there here
  refine ⟨sum_le length all, less.imp (sum_lt length all found now) fun ⟨fewer, still, same⟩ => ?_⟩
  refine sum_lt length (fun place x y there here => ?_) found now fewer
  by_cases eq : place = index
  · subst eq
    obtain rfl := Option.some.inj (found.symm.trans there)
    obtain rfl := Option.some.inj (now.symm.trans here)
    exact Nat.le_of_lt fewer
  · rw [same place eq] at here
    obtain rfl := Option.some.inj (there.symm.trans here)
    exact Nat.le_of_eq (congrArg x.waiting still)

theorem due_others {peers : List Peer} {index : Nat} {new : Peer} (server : Document) (place : Nat)
    (x y : Peer) (ne : place ≠ index) (there : peers[place]? = some x)
    (here : (peers.set index new)[place]? = some y) : y.due server ≤ x.due server := by
  rw [List.getElem?_set_ne (Ne.symm ne)] at here
  obtain rfl := Option.some.inj (there.symm.trans here)
  exact Nat.le_refl _

theorem Sound.delivers_toClient {before after : Network} (sound : before.Sound) {index : Nat}
    {peer : Peer} {live : Connection} (found : before.peers[index]? = some peer)
    (online : peer.connection = some live) (sent : live.inbox ≠ [])
    (delivered : before.toClient index = some after) :
    after.due ≤ before.due ∧ (after.due < before.due ∨ after.waiting < before.waiting) := by
  unfold Network.toClient at delivered
  rw [found] at delivered
  obtain ⟨next, received, rfl⟩ := Option.map_eq_some_iff.1 delivered
  have inside := (List.getElem?_eq_some_iff.1 found).1
  obtain ⟨due, fewer⟩ :=
    (sound.linked peer (List.mem_of_getElem? found)).receive_due online sent received
  exact closer found (List.getElem?_set_self inside) (List.length_set ..) (due_others _)
    (Nat.le_of_eq due) (.inr ⟨fewer, rfl, fun place ne => List.getElem?_set_ne (Ne.symm ne)⟩)

theorem Sound.delivers_sendAgain {before : Network} (sound : before.Sound) {index : Nat} {peer : Peer}
    {live : Connection} {file : Client} (found : before.peers[index]? = some peer) (online : peer.connection = some live)
    (outbox : live.outbox = []) (inbox : live.inbox = []) (open' : peer.client = some file) (again : file.sendAgain ≠ none) :
    let after := before.update index (·.sendAgain)
    after.due ≤ before.due ∧ (after.due < before.due ∨ after.waiting < before.waiting) := by
  have inside := (List.getElem?_eq_some_iff.1 found).1
  have linked := sound.linked peer (List.mem_of_getElem? found)
  obtain ⟨message, left⟩ := Option.ne_none_iff_exists'.1 again
  obtain ⟨sent, waits, rfl⟩ := Client.sendAgain_eq_some left
  obtain ⟨user, session, client, connection, late⟩ := peer
  obtain ⟨subscribed, _, _⟩ := live
  obtain rfl : connection = _ := online
  obtain rfl : client = _ := open'
  obtain rfl := outbox
  obtain rfl := inbox
  obtain ⟨_, same, empty, _⟩ := Collab.Linked.same linked
  obtain rfl := Option.some.inj same
  have new : ¬Known before.server session (.submit file.doc file.revision sent) := by simp [Known, empty]
  have none : file.unsent before.server session [.submit file.doc file.revision sent] = 0 :=
    Client.unsent_eq_zero (List.mem_singleton_self _) new
  simp only [Network.update, found]
  refine closer found (List.getElem?_set_self inside) (List.length_set ..) (due_others _) ?_
    (.inr ⟨?_, rfl, fun place ne => List.getElem?_set_ne (Ne.symm ne)⟩)
  · simp [Peer.due, Peer.sendAgain, Peer.send, Connection.send]
  · simp [Peer.waiting, Peer.sendAgain, Peer.send, Connection.send, left, none]
    simp [Client.unsent, waits, empty]
    omega

theorem Sound.delivers_toServer {before after : Network} (sound : before.Sound) {index : Nat}
    {time : Time} {peer : Peer} {live : Connection} (found : before.peers[index]? = some peer)
    (online : peer.connection = some live) (sent : live.outbox ≠ [])
    (delivered : before.toServer index time true = some after) :
    after.due ≤ before.due ∧ (after.due < before.due ∨ after.waiting < before.waiting) := by
  have inside := (List.getElem?_eq_some_iff.1 found).1
  have linked := sound.linked peer (List.mem_of_getElem? found)
  obtain ⟨subscribed, outbox, inbox⟩ := live
  cases outbox with
  | nil => contradiction
  | cons message outbox =>
    unfold Peer.Linked at linked
    rw [online] at linked
    have fits := linked.outbox rfl message (List.mem_cons_self ..)
    simp only [Network.toServer, found, online] at delivered
    rcases linked.serve (origin := peer.origin time) rfl fits with
      ⟨known, received⟩ | ⟨server, entry, received, accepted, answers⟩
    · rw [received] at delivered
      obtain rfl := Option.some.inj delivered
      by_cases subscribes : message.subscribes = true
      · obtain rfl := linked.unsubscribed subscribes
        have less : Peer.due { peer with connection := some {
            subscribed := false || message.subscribes
            outbox
            inbox := inbox ++ before.server.answer before.doc peer.session message } }
            before.server < peer.due before.server := by
          simp [Peer.due, online, subscribes]
        exact closer found (List.getElem?_set_self inside) (List.length_set ..)
          (due_others _) (Nat.le_of_lt less) (.inl less)
      · have nothing : before.server.answer before.doc peer.session message = [] := by
          cases message <;> first | rfl | exact absurd rfl subscribes
        refine closer found (List.getElem?_set_self inside) (List.length_set ..) (due_others _) ?_
          (.inr ⟨?_, rfl, fun place ne => List.getElem?_set_ne (Ne.symm ne)⟩)
        · simp [Peer.due, online, subscribes, Network.announce]
        · simp [Peer.waiting, online, nothing, Network.announce, Client.unsent_known known]
    · rw [received] at delivered
      obtain rfl := Option.some.inj delivered
      obtain ⟨file, _, open', _⟩ := id answers
      have follows := linked.follows open'
      rw [open'] at answers
      have less := Client.due_answers accepted follows.here.last answers
      have due : Peer.due { peer with connection := some {
            subscribed := subscribed || message.subscribes
            outbox
            inbox := inbox ++ before.server.answer before.doc peer.session message } }
          server < peer.due before.server := by
        simp only [Peer.due, online, open', Option.map_some, Option.getD_some]
        cases subscribed <;> cases message.subscribes <;> simp <;> omega
      rw [← Peer.due_hear _ before.doc server.revision entry] at due
      refine closer found (by simp [Network.announce, inside]) (by simp [Network.announce]) ?_
        (Nat.le_of_lt due) (.inl due)
      intro place x y ne there here
      simp only [Network.announce, List.getElem?_map, List.getElem?_set_ne (Ne.symm ne), there,
        Option.map_some] at here
      obtain rfl := Option.some.inj here
      rw [Peer.due_hear]
      exact (sound.linked x (List.mem_of_getElem? there)).due_accept accepted

theorem Sound.delivers {before after : Network} (sound : before.Sound)
    (delivers : Delivers before after) : after.Sound ∧
      after.due ≤ before.due ∧ (after.due < before.due ∨ after.waiting < before.waiting) := by
  cases delivers with
  | @sendAgain index _ _ _ found online outbox inbox open' again sent =>
    subst sent
    exact ⟨sound.update index (fun _ => rfl) fun _ linked => linked.sendAgain,
      sound.delivers_sendAgain found online outbox inbox open' again⟩
  | @toServer index time _ _ found online sent delivered =>
    obtain ⟨_, step, next⟩ := sound.toServer index time true
    obtain rfl := Option.some.inj (step.symm.trans delivered)
    exact ⟨next, sound.delivers_toServer found online sent delivered⟩
  | @toClient index _ _ found online sent delivered =>
    obtain ⟨_, step, next⟩ := sound.toClient index
    obtain rfl := Option.some.inj (step.symm.trans delivered)
    exact ⟨next, sound.delivers_toClient found online sent delivered⟩

theorem Sound.ends {states : Nat → Network} (sound : (states 0).Sound)
    (deliver : ∀ n, Delivers (states n) (states (n + 1)) ∨ ∀ next, ¬Delivers (states n) next) :
    ∃ n, (states n).Sound ∧ ∀ next, ¬Delivers (states n) next := by
  rcases deliver 0 with delivers | none
  · have ⟨next, le, less⟩ := sound.delivers delivers
    obtain ⟨n, last⟩ := Sound.ends (states := fun n => states (n + 1)) next (deliver <| · + 1)
    exact ⟨n + 1, last⟩
  · exact ⟨0, sound, none⟩
termination_by ((states 0).due, (states 0).waiting)
decreasing_by exact less.elim (Prod.Lex.left _ _) (Prod.Lex.right' _ le)

/--
After any events, let messages arrive in any order that keeps each connection in order, one at a time
for as long as there are any, and let the server have room for each of them. An edit that it had no room for before
is sent again once nothing else is on its way. The messages run out, and every client that is online then has the server's
text, with everything that people suggest in it.
-/
theorem settles (doc : DocId) (server : Document) (events : List Event) (states : Nat → Network)
    (start : run { doc, server } events = some (states 0))
    (deliver : ∀ n, Delivers (states n) (states (n + 1)) ∨ ∀ next, ¬Delivers (states n) next) :
    ∃ n, ∀ peer ∈ (states n).peers, ∀ connection, peer.connection = some connection →
      connection.outbox = [] ∧ connection.inbox = [] ∧
        ∃ file, peer.client = some file ∧ file.text = (states n).server.text ∧ file.review = (states n).server.draft.review := by
  obtain ⟨_, ran, sound⟩ := (Sound.start doc server).run events
  obtain rfl := Option.some.inj (start.symm.trans ran)
  obtain ⟨n, sound, none⟩ := sound.ends deliver
  refine ⟨n, fun peer mem connection online => ?_⟩
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.1 mem
  have outbox : connection.outbox = [] := Classical.byContradiction fun sent =>
    have ⟨next, delivered, _⟩ := sound.toServer index 0 true
    none next (.toServer found online sent delivered)
  have inbox : connection.inbox = [] := Classical.byContradiction fun sent =>
    have ⟨next, delivered, _⟩ := sound.toClient index
    none next (.toClient found online sent delivered)
  obtain ⟨file, open', same⟩ := sound.same mem online outbox inbox
  have again : file.sendAgain = Option.none := Classical.byContradiction fun again =>
    none _ (.sendAgain found online outbox inbox open' again rfl)
  exact ⟨outbox, inbox, file, open', same again⟩

end Network

end Collab

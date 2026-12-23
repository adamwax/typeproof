import Collab.Document.History
import Collab.Network.Client
import Collab.Network.Server

namespace Collab

def Peer.Linked (peer : Peer) (id : DocId) (server : Document) : Prop :=
  Collab.Linked id server peer.session peer.client peer.connection peer.late

namespace Peer

variable {id : DocId} {server after : Document} {entry : Entry} {peer : Peer}

theorem Linked.hear (linked : peer.Linked id server) (accepted : server.accept entry = some after)
    (whose : entry.origin.session ≠ peer.session ∨ Answers server peer.session peer.client entry) :
    (peer.hear id after.revision entry).Linked id after :=
  linked.accept accepted whose

theorem Linked.edit (linked : peer.Linked id server) (edit : Submission) : (peer.edit edit).Linked id server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  unfold Peer.edit
  split
  · rename_i update h
    obtain ⟨file, rfl, h⟩ := Option.bind_eq_some_iff.1 h
    exact Collab.Linked.edit linked h
  · exact linked

theorem Linked.disconnect (linked : peer.Linked id server) : peer.disconnect.Linked id server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  cases connection with
  | none => exact linked
  | some live => exact Collab.Linked.disconnect linked

theorem Linked.reconnect (linked : peer.Linked id server) :
    (peer.reconnect id).Linked id server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  cases connection with
  | some live => exact linked
  | none =>
    cases client with
    | none => exact Collab.Linked.open linked
    | some file => exact Collab.Linked.resume linked

theorem Linked.sendAgain (linked : peer.Linked id server) : peer.sendAgain.Linked id server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  cases client with
  | none => simpa [Peer.sendAgain, Peer.send, Connection.send, Peer.Linked] using linked
  | some file => exact Collab.Linked.sendAgain linked

theorem Linked.receive (linked : peer.Linked id server) :
    ∃ next, peer.receive = some next ∧ next.session = peer.session ∧ next.Linked id server := by
  obtain ⟨user, session, client, connection, late⟩ := peer
  match connection, linked with
  | none, linked => exact ⟨_, rfl, rfl, linked⟩
  | some { inbox := [], .. }, linked => exact ⟨_, rfl, rfl, linked⟩
  | some { subscribed, outbox, inbox := message :: inbox }, linked =>
    rcases Collab.Linked.receive linked with
      ⟨revision, text, review, rfl, rfl, linked⟩ | ⟨file, update, rfl, received, linked⟩
    · exact ⟨_, rfl, rfl, linked user⟩
    · exact ⟨{
          user, session, late
          client := some update.client
          connection := some (Connection.send { subscribed, outbox, inbox } update.send) },
        by simp [Peer.receive, received, Peer.send], rfl, linked⟩

end Peer

namespace Network

@[simp]
theorem session_edit (peer : Peer) (edit : Submission) : (peer.edit edit).session = peer.session := by
  unfold Peer.edit; split <;> rfl

@[simp]
theorem session_disconnect (peer : Peer) : peer.disconnect.session = peer.session := by
  unfold Peer.disconnect; split <;> rfl

@[simp]
theorem session_reconnect (peer : Peer) (id : DocId) : (peer.reconnect id).session = peer.session := by
  unfold Peer.reconnect; split <;> rfl

theorem mem_set {peers : List Peer} {index : Nat} {new other : Peer}
    (mem : other ∈ peers.set index new) :
    other = new ∨ ∃ place, place ≠ index ∧ peers[place]? = some other := by
  obtain ⟨place, found⟩ := List.mem_iff_getElem?.1 mem
  rw [List.getElem?_set] at found
  split at found
  · split at found
    · exact .inl (Option.some.inj found).symm
    · contradiction
  · rename_i ne
    exact .inr ⟨place, Ne.symm ne, found⟩

theorem sessions_set {peers : List Peer} {index : Nat} {old new : Peer}
    (found : peers[index]? = some old) (same : new.session = old.session) :
    (peers.set index new).map (·.session) = peers.map (·.session) := by
  refine List.ext_getElem? fun place => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.1 found
  split
  · rename_i h; subst h; simp [same, inside, eq]
  · rfl

theorem session_ne {peers : List Peer} (distinct : (peers.map (·.session)).Nodup) {i j : Nat}
    {a b : Peer} (ha : peers[i]? = some a) (hb : peers[j]? = some b) (ne : i ≠ j) :
    a.session ≠ b.session := fun same => ne <| by
  have inside : i < (peers.map (·.session)).length := by
    rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 ha).1
  exact (distinct.getElem?_inj inside).1 (by simp [ha, hb, same])

/-- Every client is linked to the server, and no two clients share a session. -/
structure Sound (network : Network) : Prop where
  linked : ∀ peer ∈ network.peers, peer.Linked network.doc network.server
  named : ∀ peer ∈ network.peers, peer.session ≠ ""
  distinct : (network.peers.map (·.session)).Nodup

theorem Sound.set {network : Network} (sound : network.Sound) {index : Nat} {old new : Peer}
    (found : network.peers[index]? = some old) (same : new.session = old.session)
    (linked : new.Linked network.doc network.server) :
    Sound { network with peers := network.peers.set index new } where
  linked peer mem := by
    rcases mem_set mem with rfl | ⟨place, _, other⟩
    · exact linked
    · exact sound.linked peer (List.mem_of_getElem? other)
  named peer mem := by
    rcases mem_set mem with rfl | ⟨place, _, other⟩
    · exact same ▸ sound.named old (List.mem_of_getElem? found)
    · exact sound.named peer (List.mem_of_getElem? other)
  distinct := by
    show ((network.peers.set index new).map _).Nodup
    rw [sessions_set found same]
    exact sound.distinct

theorem Sound.update {network : Network} (sound : network.Sound) (index : Nat) {change : Peer → Peer}
    (same : ∀ peer, (change peer).session = peer.session)
    (linked : ∀ peer : Peer, peer.Linked network.doc network.server →
      (change peer).Linked network.doc network.server) : (network.update index change).Sound := by
  unfold Network.update
  split
  · exact sound
  · rename_i peer found
    exact sound.set found (same peer) (linked peer (sound.linked peer (List.mem_of_getElem? found)))

/-- All clients stay linked when the server accepts an edit that nobody but its own client could wait for. -/
theorem Sound.announce {network : Network} (sound : network.Sound) {after : Document} {entry : Entry}
    (accepted : network.server.accept entry = some after)
    (whose : ∀ peer ∈ network.peers, entry.origin.session ≠ peer.session ∨
      Answers network.server peer.session peer.client entry) :
    ({ network with server := after }.announce (some entry)).Sound where
  linked other mem := by
    obtain ⟨peer, inside, rfl⟩ := List.mem_map.1 mem
    exact (sound.linked peer inside).hear accepted (whose peer inside)
  named other mem := by
    obtain ⟨peer, inside, rfl⟩ := List.mem_map.1 mem
    exact sound.named peer inside
  distinct := by
    show ((network.peers.map _).map _).Nodup
    rw [List.map_map]
    exact sound.distinct

theorem Sound.toClient {network : Network} (sound : network.Sound) (index : Nat) :
    ∃ next, network.toClient index = some next ∧ next.Sound := by
  unfold Network.toClient
  split
  · exact ⟨network, rfl, sound⟩
  · rename_i peer found
    obtain ⟨next, received, same, linked⟩ := (sound.linked peer (List.mem_of_getElem? found)).receive
    exact ⟨_, by rw [received]; rfl, sound.set found same linked⟩

/-- Only the client that waits for an edit shares its session. -/
theorem Sound.whose {network : Network} (sound : network.Sound) {index : Nat} {peer : Peer}
    (found : network.peers[index]? = some peer) {entry : Entry}
    (answers : Answers network.server peer.session peer.client entry) :
    ∀ other ∈ network.peers, entry.origin.session ≠ other.session ∨
      Answers network.server other.session other.client entry := by
  intro other mem
  obtain ⟨place, there⟩ := List.mem_iff_getElem?.1 mem
  by_cases same : index = place
  · subst same
    obtain rfl := Option.some.inj (found.symm.trans there)
    exact .inr answers
  · obtain ⟨_, _, _, _, _, own, _⟩ := answers
    exact .inl (own ▸ session_ne sound.distinct found there same)

theorem Sound.toServer {network : Network} (sound : network.Sound) (index : Nat) (time : Time) (isRoom : Bool) :
    ∃ next, network.toServer index time isRoom = some next ∧ next.Sound := by
  unfold Network.toServer
  split
  · exact ⟨network, rfl, sound⟩
  · rename_i peer found
    have linked := sound.linked peer (List.mem_of_getElem? found)
    split
    · rename_i subscribed message outbox inbox live
      unfold Peer.Linked at linked
      rw [live] at linked
      have fits := linked.outbox rfl message (List.mem_cons_self ..)
      rcases linked.serve (origin := peer.origin time) rfl fits with
        ⟨known, received⟩ | ⟨after, entry, received, accepted, answers⟩
      · rw [received]
        exact ⟨_, rfl, sound.set found rfl (by simpa [Peer.Linked] using linked.deliver (.inl ⟨rfl, known⟩))⟩
      · rw [received]
        cases isRoom with
        | false => exact ⟨_, rfl, sound.set found rfl (linked.deliver (.inr ⟨rfl, answers.isSome⟩))⟩
        | true =>
        refine ⟨_, rfl, ?_⟩
        have announced := sound.announce accepted (sound.whose found answers)
        have := announced.set (index := index) (old := peer.hear network.doc after.revision entry)
          (new := Peer.hear { peer with connection := some {
              subscribed := subscribed || message.subscribes
              outbox
              inbox := inbox ++ network.server.answer network.doc peer.session message } }
            network.doc after.revision entry)
          (by simp [Network.announce, found]) rfl (linked.deliver_new accepted answers)
        simpa [Network.announce, List.map_set] using this
    · exact ⟨network, rfl, sound⟩

theorem Sound.late {network : Network} (sound : network.Sound) (index message : Nat) (time : Time) :
    ∃ next, network.late index message time = some next ∧ next.Sound := by
  unfold Network.late
  split
  · exact ⟨network, rfl, sound⟩
  · rename_i peer found
    have linked := sound.linked peer (List.mem_of_getElem? found)
    split
    · exact ⟨network, rfl, sound⟩
    · rename_i message there
      have fits := linked.late message (List.mem_of_getElem? there)
      rcases linked.serve (origin := peer.origin time) rfl fits with
        ⟨_, received⟩ | ⟨after, entry, received, accepted, answers⟩
      · rw [received]
        exact ⟨_, rfl, sound⟩
      · rw [received]
        exact ⟨_, rfl, sound.announce accepted (sound.whose found answers)⟩

theorem Sound.amend {network : Network} (sound : network.Sound) {change : Document → Document × Option Entry}
    (amended : network.server.Amended (change network.server)) : (network.amend change).Sound := by
  unfold Network.amend
  rcases amended with nothing | ⟨after, entry, made, accepted, anonymous⟩
  · rw [nothing]
    exact sound
  · rw [made]
    exact sound.announce accepted fun peer mem => .inl (anonymous ▸ (sound.named peer mem).symm)

theorem Sound.step {network : Network} (sound : network.Sound) (event : Event) :
    ∃ next, network.step event = some next ∧ next.Sound := by
  cases event with
  | join user session =>
    simp only [Network.step]
    split
    · rename_i fresh
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · intro peer mem
        rcases List.mem_cons.1 mem with rfl | mem
        · exact Collab.Linked.open ⟨(nomatch ·), (nomatch ·), (nomatch ·), fun _ mem => nomatch mem⟩
        · exact sound.linked peer mem
      · intro peer mem
        rcases List.mem_cons.1 mem with rfl | mem
        · exact fresh.1
        · exact sound.named peer mem
      · refine List.nodup_cons.2 ⟨fun mem => ?_, sound.distinct⟩
        obtain ⟨peer, mem, same⟩ := List.mem_map.1 mem
        exact fresh.2 peer mem same
    · exact ⟨network, rfl, sound⟩
  | edit index edit => exact ⟨_, rfl, sound.update index (session_edit · edit) fun _ linked => linked.edit edit⟩
  | disconnect index =>
    exact ⟨_, rfl, sound.update index session_disconnect fun _ linked => linked.disconnect⟩
  | reconnect index =>
    exact ⟨_, rfl, sound.update index (session_reconnect · _) fun _ linked => linked.reconnect⟩
  | toServer index time isRoom => exact sound.toServer index time isRoom
  | sendAgain index => exact ⟨_, rfl, sound.update index (fun _ => rfl) fun _ linked => linked.sendAgain⟩
  | late index message time => exact sound.late index message time
  | toClient index => exact sound.toClient index
  | restore user time revision => exact ⟨_, rfl, sound.amend (Document.amended_restore ..)⟩
  | accept user time which => exact ⟨_, rfl, sound.amend (Document.amended_accept ..)⟩
  | reject user time which => exact ⟨_, rfl, sound.amend (Document.amended_reject ..)⟩
  | reopen user time revision => exact ⟨_, rfl, sound.amend (Document.amended_reopen ..)⟩

theorem Sound.start (doc : DocId) (server : Document) : Sound { doc, server } :=
  ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), List.nodup_nil⟩

theorem Sound.run {network : Network} (sound : network.Sound) (events : List Event) :
    ∃ last, network.run events = some last ∧ last.Sound := by
  induction events generalizing network with
  | nil => exact ⟨network, rfl, sound⟩
  | cons event events ih =>
    obtain ⟨next, step, sound⟩ := sound.step event
    obtain ⟨last, rest, sound⟩ := ih sound
    exact ⟨last, by rw [Network.run, List.foldlM_cons, step]; exact rest, sound⟩

theorem Sound.same {network : Network} (sound : network.Sound) {peer : Peer}
    (mem : peer ∈ network.peers) {connection : Connection} (online : peer.connection = some connection)
    (outbox : connection.outbox = []) (inbox : connection.inbox = []) :
    ∃ file, peer.client = some file ∧ (file.sendAgain = none →
      file.text = network.server.text ∧ file.review = network.server.draft.review) := by
  obtain ⟨subscribed, _, _⟩ := connection
  subst outbox inbox
  have linked := sound.linked peer mem
  unfold Peer.Linked at linked
  rw [online] at linked
  obtain ⟨file, found, _, same⟩ := linked.same
  exact ⟨file, found, fun done => ⟨(same done).1, (same done).2.1⟩⟩

/--
Any number of clients open a file, edit it, suggest changes, decide about them, lose their connections, and
come back, and messages arrive in any order that keeps each connection in order. What was sent on a lost
connection may arrive late, more than once, or never. The server may have no room to save an edit, and a client
may send that again at any time. Then neither the server nor a client ever rejects a message, and a client with no
message on its way in either direction and nothing to send again has the server's text, with everything that people
suggest in it.
-/
theorem converges (doc : DocId) (server : Document) (events : List Event) :
    ∃ network, run { doc, server } events = some network ∧
      ∀ peer ∈ network.peers, ∀ connection, peer.connection = some connection →
        connection.outbox = [] → connection.inbox = [] →
          ∃ file, peer.client = some file ∧ (file.sendAgain = none →
            file.text = network.server.text ∧ file.review = network.server.draft.review) :=
  have ⟨network, run, sound⟩ := (Sound.start doc server).run events
  ⟨network, run, fun _ mem _ online outbox inbox => sound.same mem online outbox inbox⟩

end Network

end Collab

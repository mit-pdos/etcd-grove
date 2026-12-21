/-
**The watch service's message models** (pure; split out of `InvWatchStream.lean` in the mvcc API
migration, 2026-11-05, so that the send loop's pure models are checked without the server): a
request's model `WatchReqM` (the oneof: a create request's fields `CreateReqM`, a cancel's watch id,
a progress request, or `other`), a response's model `WatchRespM` (the wire's fields and, as ghost
data, the mvcc response it carries: its index in the send loop's received list and the API's
`WResp`), the restrictions (`watchReqOk`), what a control response answers (`ctrlAnswers`), the
range a create registers (`createRangeOk`), and the send loop's bookkeeping of the mvcc responses it
forwards (`mvccResp`, `idLive`, `sentEvsOf`, `fwdEvs`, `fwdIdx`; the draft
`notes/mvcc-api-clients/WatchSpecs.lean` §2).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchApi
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## The models (pure) -/

/-- **A `*pb.WatchCreateRequest`** as the server reads it. -/
structure CreateReqM where
  key : GoString
  rangeEnd : GoString
  startRev : w64
  progressNotify : Bool
  filters : List w32
  prevKv : Bool
  watchId : w64
  fragment : Bool
  /-- (ghost, not on the wire) the client promises the watch's completeness (`cplCond`, the
  client's): the server no longer reads it (W2 of `notes/watch-cut-plan.md`: a progress
  notification is above every watcher's first revision, by `progressIfSync`'s guard). -/
  sr : Bool := false
  /-- (ghost, not on the wire; G2, 2026-10-30) the client's bound on the auth store's published
  index when it sent the create (`watchUp`: `authPubLbM` of it comes with the request), at which
  the server's check is fresh (`watchAuthed`). A plain create's is `0`. -/
  bound : Nat := 0

/-- **A `*pb.WatchRequest`** as the server reads it: its oneof. `other` is a request the server
ignores (an empty oneof, or a wrapper whose request is `nil`). -/
inductive WatchReqM where
  | create (c : CreateReqM)
  | cancel (id : w64)
  | progress
  | other

/-- **A `*pb.WatchResponse`** as the wire carries it, with the mvcc response it carries as ghost
data (`src`, `none` for a control response; for one of the mvcc stream's, its index `n` in the send
loop's received list and the API's response; not on the wire). -/
structure WatchRespM where
  hdr : HdrM
  watchId : w64
  created : Bool
  canceled : Bool
  compactRev : w64
  cancelReason : GoString
  fragment : Bool
  evs : List mvcc.EvM
  src : Option (Nat × mvcc.api.WResp)

instance CreateReqM.countable : Pos.Countable CreateReqM :=
  .ofInjective (fun c => Pos.Countable.encode (c.key, c.rangeEnd, c.startRev, c.progressNotify,
      c.filters, c.prevKv, c.watchId, c.fragment, c.sr, c.bound))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

/-- The oneof as a sum (for its countability). -/
def WatchReqM.enc : WatchReqM → CreateReqM ⊕ (w64 ⊕ Bool)
  | .create c => .inl c
  | .cancel id => .inr (.inl id)
  | .progress => .inr (.inr true)
  | .other => .inr (.inr false)

instance WatchReqM.countable : Pos.Countable WatchReqM :=
  .ofInjective (fun m => Pos.Countable.encode m.enc)
    (fun a b h => by
      have h' := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [WatchReqM.enc])

instance WatchRespM.countable : Pos.Countable WatchRespM :=
  .ofInjective (fun m => Pos.Countable.encode ((m.hdr.clusterId, m.hdr.memberId, m.hdr.revision,
      m.hdr.raftTerm, m.hdr.leaderId), m.watchId, m.created, m.canceled, m.compactRev,
      m.cancelReason, m.fragment, m.evs, m.src))
    (fun a b h => by
      have := Pos.encode_inj h
      rcases a with ⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩
      rcases b with ⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩
      simp_all)

/-- **The restrictions of the watch server's proof** (`upRestricted`): previous key-values,
filters and fragments are all allowed (k8s 7f-3b: `prev_kv`, the send loop's `PrevKv` write and
the store read behind it are proved, `evsSentOk`; #101 item 11, 2026-12-21, I-W: any filter types,
the registered watcher's filters `filterPreds` of them; and `fragment`, the send loop cutting the
watch's responses with `sendFragments`, the reply protocol's `mvccFragOk`); no request is
`other` (an empty oneof or a `nil` inner request: the translation
of `recvLoop`'s `default:` branch reads the type switch's variable `uv`, which Goose leaves
unbound there, a translator bug, `notes/STATUS.md`; etcd's client never sends one). And (the
watch slice's unit W-C) a create request asks for no watch id of its own (`WatchId = 0`,
`AutoWatchID`): this excludes clients choosing their own watch ids, which etcd's client never
does (`watch.go`'s `toPB` leaves it `0`); it is what makes the server's ids unique per stream,
the premise `srvEventIdsAssigned` of the client's watch true of the server
(`client/v3/InvWatch.lean`). -/
def watchReqOk : WatchReqM → Prop
  | .create c => c.watchId = W64 0
  | .other => False
  | _ => True

/-- **What a control response answers** (pure): a create request's `Created` response (no events,
no compaction, not fragmented, no ghost source): canceled with the watch id `-1` (a negative
start revision, the compacted response; the permission check failed; or mvcc's `Watch` refused:
an empty range, a duplicate id), or registered, not canceled, with the requested id if it was
not `0` (`AutoWatchID`), at a start revision at least `0`; a cancel request's `Canceled` response
with its id. -/
def ctrlAnswers (req : WatchReqM) (m : WatchRespM) : Prop :=
  m.src = none ∧ m.evs = [] ∧ m.compactRev = W64 0 ∧ m.fragment = false ∧
  match req with
  | .create c => m.created = true ∧
      ((m.canceled = true ∧ m.watchId = W64 (-1)) ∨
       (m.canceled = false ∧ 0 ≤ sint.Z c.startRev ∧
         (c.watchId ≠ W64 0 → m.watchId = c.watchId)))
  | .cancel id => m.created = false ∧ m.canceled = true ∧ m.watchId = id
  | _ => False

/-- **The range `r` a create request `c` registers** with the watch id `id` (`recvLoop`'s
normalization): an empty key is `"\x00"` (the smallest key); an empty range end is a single key
(`RangeEnd = nil`); the range end `"\x00"` is "from the key on" (`RangeEnd = []byte{}`, not
`nil`: the end `some []`); any other range end is kept. -/
def createRgOk (c : CreateReqM) (id : w64) (r : mvcc.WatchRange) : Prop :=
  r.key = (if c.key = [] then [W8 0] else c.key) ∧ r.startRev = c.startRev ∧ r.id = id ∧
  (if c.rangeEnd = [] then r.end? = none
   else if c.rangeEnd = [W8 0] then r.end? = some []
   else r.end? = some c.rangeEnd)

/-- **The selection `s` a create request `c` registers** with the watch id `id` (I-W): its range
(`createRgOk`), and filters those of the request's filter types (`FiltersFromRequest`, #101 item
11, 2026-12-21). -/
def createRangeOk (c : CreateReqM) (id : w64) (s : WSel) : Prop :=
  createRgOk c id s.rg ∧ filterPreds s.flt = filterPreds c.filters

/-- The registered selection's filters keep what the request's filter types keep. -/
theorem fltKeeps_of_createRangeOk {c : CreateReqM} {id : w64} {s : WSel} (h : createRangeOk c id s)
    (ev : mvcc.EvM) : fltKeeps s.flt ev = fltKeeps c.filters ev := by
  rw [← filterPreds_all, h.2, filterPreds_all]

/-- **The response the send loop makes of the `n`-th received response `x`** with the header `h`
(its revision `x.rev`) and the events `evs` (`x`'s, each with the previous key-value the send loop
wrote into it, k8s 7f-3b: `evsSentOk`): `x`'s watch id and compaction revision, canceled if that
is set (a watch behind the compaction revision: `chooseAll`'s response; watches across a
compaction, D6, 2026-11-01), not created, no reason, not fragmented, `(n, x)` as its ghost
source. -/
def mvccResp (n : Nat) (x : mvcc.api.WResp) (h : HdrM) (evs : List mvcc.EvM) : WatchRespM :=
  { hdr := h, watchId := x.id, created := false, canceled := decide (x.compactRev ≠ W64 0),
    compactRev := x.compactRev, cancelReason := [], fragment := false, evs := evs,
    src := some (n, x) }

/-- **An event is a create** (`v3rpc.IsCreateEvent`, `mvccpb.Event.IsCreate`): a put whose key-value
was created at its modification. The send loop reads no previous key-value for one. -/
def evIsCreate (ev : mvcc.EvM) : Prop := ev.del = false ∧ ev.kv.createRev = ev.kv.modRev

instance (ev : mvcc.EvM) : Decidable (evIsCreate ev) := by unfold evIsCreate; infer_instance

/-- **The watch id `X` is live after the responses `L`** (pure; the watch slice's unit W-C): the
last control response for `X` among `L` is a created, not canceled, one. The send loop sends an
mvcc response of an id other than `-1` only while it is (`ids`), and a client that saw `X`
canceled is sent nothing more for it. -/
def idLive (L : List WatchRespM) (X : w64) : Prop :=
  ((L.filter (fun m => decide (m.src = none ∧ m.watchId = X))).getLast?.map
    (fun m => m.created && !m.canceled)) = some true

/-- **The source of a message that completes its response** (I-W; #101 item 11, fragments): a whole
message's or a last fragment's (`fragment = false`) ghost source; none for a fragment with more to come, whose
response the next messages complete (`sendFragments`), or for a control response. -/
def WatchRespM.srcDone (m : WatchRespM) : Option (Nat × mvcc.api.WResp) :=
  if m.fragment then none else m.src

theorem WatchRespM.srcDone_whole {m : WatchRespM} (h : m.fragment = false) : m.srcDone = m.src := by
  simp [WatchRespM.srcDone, h]

theorem WatchRespM.srcDone_none {m : WatchRespM} (h : m.src = none) : m.srcDone = none := by
  simp [WatchRespM.srcDone, h]

theorem WatchRespM.srcDone_cases {m : WatchRespM} {p : Nat × mvcc.api.WResp} (h : m.src = some p) :
    m.srcDone = some p ∨ m.srcDone = none := by
  unfold WatchRespM.srcDone; split
  · exact Or.inr rfl
  · exact Or.inl h

theorem WatchRespM.srcDone_src {m : WatchRespM} {p : Nat × mvcc.api.WResp} (h : m.srcDone = some p) :
    m.src = some p := by
  unfold WatchRespM.srcDone at h; split at h
  · cases h
  · exact h

/-- The mvcc responses with events of the id `X` among the responses `L` sent down (by id: ids are
never reused on a stream, `StreamState.cancel` keeps the entry), each counted once, at the message that
completes it (`srcDone`: #101 item 11, fragments). -/
def sentEvsOf (L : List WatchRespM) (X : w64) : List mvcc.api.WResp :=
  ((L.filterMap WatchRespM.srcDone).map Prod.snd).filter fun x => decide (x.id = X ∧ x.evs ≠ [])

/-- **What was forwarded of the id `X` before the response `x` received after `pre`** (pure;
K2e-7d, by id): for `X` live after the responses `L` sent before `x`, `x`'s own or any for `x` of
id `-1`: its responses with events sent are those received before `x`, in order (the send loop
sends a live id's responses at once, and flushes an id's buffered ones right after its created
response). -/
def fwdEvs (L : List WatchRespM) (pre : List mvcc.api.WResp) (x : mvcc.api.WResp) (X : w64) :
    Prop :=
  X ≠ W64 (-1) → idLive L X → (x.id = X ∨ x.id = W64 (-1)) →
    sentEvsOf L X = (pre.filter (fun y => decide (y.id = X))).filter (fun y => decide (y.evs ≠ []))

/-- **The responses sent before the `n`-th received one were received before it** (pure;
K2e-7d): those sent while `x`'s id was live (any, for `x` of id `-1`, which is sent at once), each at the
message completing it (`srcDone`: #101 item 11, fragments). -/
def fwdIdx (L : List WatchRespM) (n : Nat) (x : mvcc.api.WResp) : Prop :=
  ∀ (i : Nat) (m' : WatchRespM) (n' : Nat) (y : mvcc.api.WResp), L[i]? = some m' →
    m'.srcDone = some (n', y) → (x.id = W64 (-1) ∨ idLive (L.take i) x.id) → n' < n

/-! ## Fragments (pure; #101 item 11: `sendFragments`, the client's reassembly) -/

/-- **`ms` is how `sendFragments` sends `m`** (I-W: the watch replies a client reassembles): `m` whole, or
fragments carrying its events in order, each with at least one, each `m` but for its events and `Fragment`, set on
all but the last. -/
def fragmentsOf (m : WatchRespM) (ms : List WatchRespM) : Prop :=
  ms = [m] ∨
  (ms ≠ [] ∧ (ms.map (·.evs)).flatten = m.evs ∧
    ∀ (i : Nat) (f : WatchRespM), ms[i]? = some f →
      f.evs ≠ [] ∧ f = { m with evs := f.evs, fragment := decide (i + 1 < ms.length) })

/-- **`ms` is a prefix of a way `sendFragments` sends `m`** (I-W). -/
def fragPrefix (m : WatchRespM) (ms : List WatchRespM) : Prop :=
  ∃ rest, fragmentsOf m (ms ++ rest)

/-- The fragment of `m` carrying the events `evs`, `Fragment` set to `more` (I-W). -/
def fragOf (m : WatchRespM) (evs : List mvcc.EvM) (more : Bool) : WatchRespM :=
  { m with evs := evs, fragment := more }

/-- `m` sent whole. -/
theorem fragmentsOf_whole (m : WatchRespM) : fragmentsOf m [m] := Or.inl rfl

theorem fragPrefix_whole (m : WatchRespM) : fragPrefix m ([] ++ [m]) := ⟨[], Or.inl rfl⟩

/-- **The responses `L` end with a complete message** (I-W: the watch replies a client reassembles; #101 item 11):
the last one, if any, is not a fragment with more to come (`Fragment` unset). The send loop sends a response's
fragments back to back, so a response's first message, and every control response, follows such a list. -/
def lastDone (L : List WatchRespM) : Prop := ∀ f, L.getLast? = some f → f.fragment = false

theorem lastDone_nil : lastDone [] := by intro f h; simp at h

theorem lastDone_snoc {L : List WatchRespM} {m : WatchRespM} (h : m.fragment = false) :
    lastDone (L ++ [m]) := by
  intro f hf
  rw [List.getLast?_append, List.getLast?_singleton] at hf
  simp only [Option.some_or, Option.some.injEq] at hf
  rw [← hf]; exact h

/-- Every message of a prefix of a cut of `M` is `M` but for its events and `Fragment`. -/
theorem fragPrefix_mem {M : WatchRespM} {ms : List WatchRespM} (h : fragPrefix M ms) :
    ∀ f ∈ ms, f = { M with evs := f.evs, fragment := f.fragment } := by
  obtain ⟨rest, hr⟩ := h
  intro f hf
  have hf' : f ∈ ms ++ rest := List.mem_append_left _ hf
  rcases hr with he | ⟨-, -, hi⟩
  · rw [he, List.mem_singleton] at hf'
    subst hf'; rfl
  · obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hf'
    obtain ⟨-, h2⟩ := hi i f hi'
    rw [h2]

/-- The messages of a prefix of a cut but the last are fragments with more to come. -/
theorem fragPrefix_init {M : WatchRespM} {ms : List WatchRespM} {m : WatchRespM}
    (h : fragPrefix M (ms ++ [m])) : ∀ f ∈ ms, f.fragment = true := by
  obtain ⟨rest, hr⟩ := h
  intro f hf
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hf
  have hil : i < ms.length := by
    refine Classical.byContradiction fun hc => ?_
    rw [List.getElem?_eq_none (by omega)] at hi'; cases hi'
  rcases hr with he | ⟨-, -, hi⟩
  · have := congrArg List.length he
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at this
    omega
  · have hg : (ms ++ [m] ++ rest)[i]? = some f := by
      rw [List.append_assoc, List.getElem?_append_left hil]; exact hi'
    obtain ⟨-, h2⟩ := hi i f hg
    rw [h2]
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      decide_eq_true_eq]
    omega

/-- A prefix of a cut is a prefix of it with one message less. -/
theorem fragPrefix_init' {M : WatchRespM} {ms : List WatchRespM} {m : WatchRespM}
    (h : fragPrefix M (ms ++ [m])) : fragPrefix M ms := by
  obtain ⟨rest, hr⟩ := h
  exact ⟨m :: rest, by simpa using hr⟩

/-- **A prefix of a cut whose last message completes it is the whole cut.** -/
theorem fragPrefix_last {M : WatchRespM} {ms : List WatchRespM} {m : WatchRespM}
    (h : fragPrefix M (ms ++ [m])) (hm : m.fragment = false) : fragmentsOf M (ms ++ [m]) := by
  obtain ⟨rest, hr⟩ := h
  rcases hr with he | ⟨hne, hfl, hi⟩
  · have hl := congrArg List.length he
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at hl
    have hms : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hms hr0
    simp only [List.nil_append, List.append_nil] at he
    rw [List.nil_append, he]; exact Or.inl rfl
  · have hr0 : rest = [] := by
      refine Classical.byContradiction fun hc => ?_
      have hg : (ms ++ [m] ++ rest)[ms.length]? = some m := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
      obtain ⟨-, h2⟩ := hi ms.length m hg
      have h3 := congrArg WatchRespM.fragment h2
      simp only [hm, List.append_assoc, List.length_append, List.length_cons, List.length_nil] at h3
      have hlen : 0 < rest.length := List.length_pos_iff.2 hc
      simp only [Bool.false_eq, decide_eq_false_iff_not] at h3
      omega
    subst hr0
    rw [List.append_nil] at hne hfl hi
    exact Or.inr ⟨hne, hfl, hi⟩

/-- A cut's events are the response's. -/
theorem fragmentsOf_evs {M : WatchRespM} {ms : List WatchRespM} (h : fragmentsOf M ms) :
    (ms.map (·.evs)).flatten = M.evs := by
  rcases h with he | ⟨-, hfl, -⟩
  · subst he; simp
  · exact hfl

/-- **The last message of a cut is the response but for its events** (the response complete,
`Fragment` unset). -/
theorem fragmentsOf_last {M : WatchRespM} {ms : List WatchRespM} {m : WatchRespM}
    (h : fragmentsOf M (ms ++ [m])) (hM : M.fragment = false) : M = { m with evs := M.evs } := by
  rcases h with he | ⟨-, -, hi⟩
  · have hl := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hms : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hms
    simp only [List.nil_append, List.cons.injEq, and_true] at he
    rw [he]
  · have hg : (ms ++ [m])[ms.length]? = some m := by simp
    obtain ⟨-, h2⟩ := hi ms.length m hg
    have hd : decide (ms.length + 1 < (ms ++ [m]).length) = false := by simp
    rw [hd, ← hM] at h2
    rw [h2]

/-- A response with no events is sent whole. -/
theorem fragPrefix_evs_nil {M : WatchRespM} {ms : List WatchRespM} {m : WatchRespM}
    (h : fragPrefix M (ms ++ [m])) (he : M.evs = []) : ms = [] ∧ m = M := by
  obtain ⟨rest, hr⟩ := h
  rcases hr with he' | ⟨-, hfl, hi⟩
  · have hl := congrArg List.length he'
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at hl
    have hms : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hms
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at he'
    exact ⟨rfl, he'.1⟩
  · exfalso
    have hg : (ms ++ [m] ++ rest)[ms.length]? = some m := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
    obtain ⟨hne, -⟩ := hi ms.length m hg
    have hmem : m.evs ∈ (ms ++ [m] ++ rest).map (·.evs) :=
      List.mem_map.2 ⟨m, List.mem_of_getElem? hg, rfl⟩
    rw [he] at hfl
    have := List.flatten_eq_nil_iff.1 hfl _ hmem
    exact hne this

/-- **A fragment run's start is unique**: two positions each following a complete message, with
fragments with more to come from each on, are the same. -/
theorem runStart_unique {L : List WatchRespM} {j0 j1 : Nat} (h0 : j0 ≤ L.length) (h1 : j1 ≤ L.length)
    (hd0 : lastDone (L.take j0)) (hd1 : lastDone (L.take j1))
    (hf0 : ∀ f ∈ L.drop j0, f.fragment = true) (hf1 : ∀ f ∈ L.drop j1, f.fragment = true) :
    j0 = j1 := by
  have key : ∀ a b : Nat, a < b → b ≤ L.length → lastDone (L.take b) →
      (∀ f ∈ L.drop a, f.fragment = true) → False := by
    intro a b hab hb hd hf
    have hlt : b - 1 < L.length := by omega
    have hl : (L.take b).getLast? = some L[b - 1] := by
      rw [List.getLast?_eq_getElem?]
      simp only [List.length_take, Nat.min_eq_left hb]
      rw [List.getElem?_take_of_lt (by omega)]
      exact List.getElem?_eq_getElem hlt
    have e1 := hd _ hl
    have hm : L[b - 1] ∈ L.drop a := by
      rw [List.mem_iff_getElem?]
      refine ⟨b - 1 - a, ?_⟩
      rw [List.getElem?_drop, show a + (b - 1 - a) = b - 1 by omega]
      exact List.getElem?_eq_getElem hlt
    have e2 := hf _ hm
    rw [e1] at e2; cases e2
  rcases Nat.lt_trichotomy j0 j1 with h | h | h
  · exact (key j0 j1 h h1 hd1 hf0).elim
  · exact h
  · exact (key j1 j0 h h0 hd0 hf1).elim

/-- `idLive` does not see mvcc messages (`src ≠ none`). -/
theorem idLive_append_src (L fs : List WatchRespM) (X : w64) (hf : ∀ f ∈ fs, f.src ≠ none) :
    idLive (L ++ fs) X ↔ idLive L X := by
  unfold idLive
  have : fs.filter (fun m => decide (m.src = none ∧ m.watchId = X)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf'
    simp only [decide_eq_true_eq, not_and]
    intro h; exact absurd h (hf f hf')
  rw [List.filter_append, this, List.append_nil]

/-- `sentEvsOf` does not see fragments with more to come. -/
theorem sentEvsOf_append_frag (L fs : List WatchRespM) (X : w64) (hf : ∀ f ∈ fs, f.fragment = true) :
    sentEvsOf (L ++ fs) X = sentEvsOf L X := by
  unfold sentEvsOf
  have : fs.filterMap WatchRespM.srcDone = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro f hf'
    simp [WatchRespM.srcDone, hf f hf']
  rw [List.filterMap_append, this, List.append_nil]

end v3rpc
end EtcdGrove
end Perennial

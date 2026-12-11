/-
**mvcc's API, its pure part** (frozen 2026-11-03, `notes/mvcc-api-candidate.md`; the statements
`Api.lean` states over it): the store's abstract state and its steps, a transaction's view, a watch
response, a watcher in the stream's state, the stream's state, the watch guarantee (`wsRecvOk`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

/-! ## The abstract state (pure) -/

/-- **The store's abstract state**: the changes of every committed revision (the first two,
revisions `0` and `1`, `NewStore`'s, empty), the compaction revision (`-1`: never compacted), and
the revision being committed (notified to the watchers, not yet visible to reads). -/
structure MvccState where
  log : Log
  crev : Int
  pending : Option (List Change)

/-- The current (committed) revision. -/
def MvccState.rev (σ : MvccState) : Nat := σ.log.length - 1

/-- The history the watchers were sent: the log with the pending revision. -/
def MvccState.notifiedLog (σ : MvccState) : Log :=
  match σ.pending with
  | none => σ.log
  | some p => σ.log ++ [p]

/-- **A commit's first step**: the changes `pend` sent to the watchers (none: nothing pending). -/
def MvccState.notify (σ : MvccState) (pend : List Change) : MvccState :=
  { σ with pending := if pend = [] then none else some pend }

/-- **A commit's second step**: the pending revision committed (visible to reads). -/
def MvccState.commitPending (σ : MvccState) : MvccState :=
  { σ with log := commitLog σ.log (σ.pending.getD []), pending := none }

/-- A compaction at `r`. -/
def MvccState.compactTo (σ : MvccState) (r : Int) : MvccState := { σ with crev := r }

/-- A new store's state: revisions `0` and `1`, both empty, never compacted, nothing pending. -/
def mvccStart : MvccState := ⟨[[], []], -1, none⟩

/-- **The states a store goes through**: from `mvccStart`, a commit's two steps (of well-formed
changes, each delete of a key present: `LogWf`; each put of a key and a value of at most
`etcdKeyMax` bytes, `ChPutsLe`: stage S1b of `notes/bbolt-integration-plan.md`, 2026-11-17, what
lets the store write an entry, a tombstone or a kept value, that bbolt can hold), compactions to a
revision above the last and at most the current one. -/
inductive MvccReachable : MvccState → Prop
  | start : MvccReachable mvccStart
  | notify (σ : MvccState) (pend : List Change) :
      MvccReachable σ → σ.pending = none → LogWf (σ.log ++ [pend]) → ChPutsLe etcdKeyMax pend →
      MvccReachable (σ.notify pend)
  | commit (σ : MvccState) : MvccReachable σ → MvccReachable σ.commitPending
  | compact (σ : MvccState) (r : Int) :
      MvccReachable σ → σ.pending = none → 0 ≤ r → σ.crev < r → r ≤ (σ.rev : Int) →
      MvccReachable (σ.compactTo r)

/-- **A transaction's view**: a read transaction at the state `σ`, or a write transaction begun at
`σ` with the pending changes `pend`. -/
inductive MTxn where
  | read (σ : MvccState)
  | write (σ : MvccState) (pend : List Change)

/-- The state the transaction began at. -/
def MTxn.state : MTxn → MvccState
  | .read σ => σ
  | .write σ _ => σ

/-- Its pending changes (none for a read transaction). -/
def MTxn.pend : MTxn → List Change
  | .read _ => []
  | .write _ pend => pend

/-- The log its reads read: a write transaction's has its pending revision appended. -/
def MTxn.readLog : MTxn → Log
  | .read σ => σ.log
  | .write σ pend => σ.log ++ [pend]

/-- The revision its reads read at (`writeRev`: the pending one once it has a change). -/
def MTxn.readRev : MTxn → w64
  | .read σ => W64 (σ.rev : Int)
  | .write σ pend => W64 ((writeRev σ.log pend : Nat) : Int)

/-- **A watch response**, as the client sees it: its watcher's id (`-1`: the whole stream's
progress), its events, its revision and its compaction revision (`0`: none). -/
structure WResp where
  id : w64
  evs : List EvM
  rev : w64
  compactRev : w64

/-- The events the responses `rs` carried for the watcher `id`, in order. -/
def recvEvs (rs : List WResp) (id : w64) : List EvM :=
  ((rs.filter fun r => decide (r.id = id)).map WResp.evs).flatten

/-- `watchBatchMaxRevs` (`watcher_group.go:28`): the most revisions one watch response's events span. -/
@[word_unfold] def watchBatchMax : Nat := 1000
/-- The distinct revisions of events. -/
def evRevs (evs : List EvM) : List w64 := (evs.map fun ev => ev.kv.modRev).eraseDups

/-- **A watcher, in the stream's state**: its range, its filters' predicates (an event a predicate
holds of is not sent), its first revision, the number of responses the stream had sent when it
registered, and whether it is live (not cancelled). -/
structure WInfo where
  rg : WatchRange
  fs : List (EvM → Bool)
  lo : Nat
  k : Nat
  live : Bool

/-- **The watch stream's state**: its watchers by id, and whether it is closed. -/
structure StreamState where
  ws : GMap w64 WInfo
  closed : Bool

def StreamState.register (S : StreamState) (id : w64) (w : WInfo) : StreamState :=
  { S with ws := S.ws.insert id w }
def StreamState.close (S : StreamState) : StreamState := { S with closed := true }
def wsStart : StreamState := ⟨∅, false⟩
/-- A cancel of `id`: the watcher, if any, not live. -/
def StreamState.cancel (S : StreamState) (id : w64) : StreamState :=
  match S.ws !! id with
  | some w => { S with ws := S.ws.insert id { w with live := false } }
  | none => S

/-- **A watch's first revision**: the start revision, or at `0` the one after the state's. -/
def watchLo (σ : MvccState) (startRev : w64) : Nat :=
  if startRev = W64 0 then σ.log.length else sint.nat startRev

/-- **The revisions `[lo, c]` of `L` change each key at most once** (vacuous when `c < lo`). -/
def onceUpTo (L : Log) (lo : Nat) (c : Int) : Prop :=
  ∀ r : Nat, lo ≤ r → (r : Int) ≤ c → ((L.getD r []).map Change.key).Nodup

/-- **The watch guarantee** of the responses `rs` a consumer received, against the store's state
`σ` and the stream's `S` (the history the watchers see is the notified log `L`, with the revision
being committed):

1. each response: a watcher's (an id the stream has) unless it is the stream's `-1`; its events at
   or below its revision; its revision a revision of `L` (but a compaction response's); a compaction
   response a watcher's, without events, at revision `0`, its compaction revision positive and at
   most the store's (round 14, A3: client/v3 relies on the `0`); each event's revision positive, a
   put's creation revision and version too (round 16: the value facts the clients' models need, at
   the result, in place of a size bound on the history); a
   `-1` response is progress, at a positive revision;
2. each watcher (while `onceUpTo L w.lo σ.crev`) has received exactly its range's events of the
   revisions `[lo, hi)` of `L`, for some `hi`, those its filters keep;
3. such a watcher's progress (a response without events and not a compaction's, the `j`-th
   received, at revision `P`, its own, or the stream's `-1` when the watcher is live and registered
   before it was sent) comes after exactly its kept events up to `P`;
4. every watcher's progress (as in 3, without its condition) is at a revision at least its first
   less one: `lo ≤ P + 1` (`progressIfSync` sends it only to synced watchers, at the store's
   revision, at least the watcher's start revision, or, started at `0`, the revision it registered
   at);
5. the revisions of the responses without events never decrease along the stream (a compaction
   response's is `0`; a progress response's the store's revision, read and sent under `s.mu`, which
   only grows).
6. (#81, the Watch reply bound) each response's events are events of the notified log, in its
   order, at no more than `watchBatchMax` revisions (`eventBatch.add`'s cap; `notify` sends one
   revision).

4-5 were added after the freeze (client/v3's migration, finding F-W1, decided by the coordinator,
2026-11-06: `notes/mvcc-api-candidate.md`): client/v3's completeness contract needs a progress
notification at or past its cursor.

The condition of 2-3 is the case the code delivers exactly: a compaction at `c` keeps only the last
change of a key at `c`, and a watcher reading revision `c` after it gets only that one
(`nonissues/etcd-mvcc-watch-compact-rev-subrev-lost.md`); it holds for every watcher of a store whose
transactions change each key at most once (etcd's, whose gRPC layer rejects others), and while the
compaction revision is below the watcher's first (the tester, which never compacts). etcd's cost:
the history's revisions change each key at most once because its gRPC layer checks each request
(`checkIntervals`), a fact its proof must carry through raft to the apply. (Margin: when it fails,
the code still delivers a sub-list; not stated.) -/
def wsRecvOk (σ : MvccState) (S : StreamState) (rs : List WResp) : Prop :=
  (∀ r ∈ rs,
    (r.id ≠ W64 (-1) → (S.ws !! r.id).isSome) ∧
    (∀ ev ∈ r.evs, sint.Z ev.kv.modRev ≤ sint.Z r.rev) ∧
    (r.compactRev = W64 0 → sint.nat r.rev < σ.notifiedLog.length) ∧
    (r.compactRev ≠ W64 0 → r.evs = [] ∧ r.id ≠ W64 (-1) ∧ r.rev = W64 0 ∧
      0 < sint.Z r.compactRev ∧ sint.Z r.compactRev ≤ σ.crev) ∧
    (r.id = W64 (-1) → r.evs = [] ∧ r.compactRev = W64 0 ∧ 1 ≤ sint.Z r.rev) ∧
    (∀ ev ∈ r.evs, 0 < sint.Z ev.kv.modRev ∧
      (ev.del = false → 0 < sint.Z ev.kv.createRev ∧ 0 < sint.Z ev.kv.version)) ∧
    List.Sublist r.evs (logEvents σ.notifiedLog 0 σ.notifiedLog.length) ∧ (evRevs r.evs).length ≤ watchBatchMax) ∧
  (∀ (id : w64) (w : WInfo), S.ws !! id = some w → onceUpTo σ.notifiedLog w.lo σ.crev →
    ∃ hi, hi ≤ σ.notifiedLog.length ∧
      recvEvs rs id = filtered w.fs (watchEvents σ.notifiedLog w.rg w.lo hi)) ∧
  (∀ (j : Nat) (r : WResp) (id : w64) (w : WInfo), rs[j]? = some r → r.evs = [] →
    r.compactRev = W64 0 → S.ws !! id = some w → onceUpTo σ.notifiedLog w.lo σ.crev →
    (r.id = id ∨ (r.id = W64 (-1) ∧ w.live = true ∧ w.k ≤ j)) →
    recvEvs (rs.take (j + 1)) id =
      filtered w.fs (watchEvents σ.notifiedLog w.rg w.lo (sint.nat r.rev + 1))) ∧
  (∀ (j : Nat) (r : WResp) (id : w64) (w : WInfo), rs[j]? = some r → r.evs = [] →
    r.compactRev = W64 0 → S.ws !! id = some w →
    (r.id = id ∨ (r.id = W64 (-1) ∧ w.live = true ∧ w.k ≤ j)) →
    (w.lo : Int) ≤ sint.Z r.rev + 1) ∧
  (∀ (i j : Nat) (y x : WResp), i < j → rs[i]? = some y → rs[j]? = some x → y.evs = [] →
    x.evs = [] → x.compactRev = W64 0 → sint.Z y.rev ≤ sint.Z x.rev)

/-- **A live key-value's values are positive** (round 16: its creation and modification revisions
and its version, a count of its puts since its creation, none wrapped): what makes etcd's own
comparators, which subtract (`txn/range.go:214-226`), order it (non-negative is what they need);
positive is what is true, and what a model of a key-value says (etcd's client model's `0 < version`,
which client/v3 takes from the history's receipt today). True of every live key-value of the store's
states: mvcc's own receipt bounds the changes it ever made. -/
def kvSortOk (e : EtcdKv) : Prop :=
  0 < sint.Z e.createRev ∧ 0 < sint.Z e.modRev ∧ 0 < sint.Z e.version

/-- **A state safe to sort** (round 15): at most `2 ^ 62` key-values (the premise of Perennial's
sort spec, its heapsort fallback's index arithmetic), each safe to sort. **The size bound is a temporary, local
assumption**: it exists only because of that limitation of Perennial's spec
(`notes/perennial-changes.md`, "`sort.Sort`'s size premise"), to go when Perennial's sort spec drops
it, so it is stated at the one place a range's results are produced (the `Range` contracts), not as
a law of the store's state that every client would thread (the user, 2026-11-03). The values' part
(`kvSortOk`) is not temporary: it is true of the store's values, and what makes etcd's own
comparators, which subtract, a strict weak order. -/
def stateOk (s : List EtcdKv) : Prop := s.length ≤ 2 ^ 62 ∧ ∀ e ∈ s, kvSortOk e

/-- The namespace an implementation reserves (a stated departure from "no internal namespaces in
masks": a library with invariants must reserve one). -/
def mvccN : Namespace := nroot .@ "mvcc"

/-! ## Lemmas of the vocabulary (stage 1; the clients' rewrites) -/

/-- A commit's first step sends the history its commit makes (`commitLog`: nothing new for no
changes). -/
theorem MvccState.notify_notifiedLog (σ : MvccState) (p : List Change) :
    (σ.notify p).notifiedLog = commitLog σ.log p := by
  unfold MvccState.notify MvccState.notifiedLog commitLog
  by_cases h : p = [] <;> simp [h]

/-- A revision's changes count once. -/
theorem logCh_append (L : Log) (p : List Change) : logCh (L ++ [p]) = logCh L + p.length := by
  simp [logCh]

/-- An empty revision adds no change. -/
theorem logCh_append_nil (L : Log) : logCh (L ++ [[]]) = logCh L := by
  simp [logCh_append]

/-- A commit's history counts the changes of the revision it adds (none when there are none). -/
theorem logCh_commitLog (L : Log) (p : List Change) : logCh (commitLog L p) = logCh (L ++ [p]) := by
  unfold commitLog
  by_cases h : p = [] <;> simp [h, logCh_append]

/-- The lessor's item map of the committed state. -/
theorem pendItems_nil [GooseExts] (L : Log) : pendItems L [] = leaseItemsOf (stateAfter L) := rfl

/-- The invariant `reach_logWf` follows from. -/
private theorem reach_logWf_aux : ∀ σ : MvccState, MvccReachable σ →
    LogWf σ.log ∧ LogWf σ.notifiedLog := by
  intro σ h
  induction h with
  | start =>
    have : LogWf mvccStart.log := by
      refine ⟨rfl, fun r cs i k hr hi => ?_⟩
      simp only [mvccStart] at hr
      rcases r with _ | _ | r
      · simp at hr; subst hr; simp at hi
      · simp at hr; subst hr; simp at hi
      · simp at hr
    exact ⟨this, this⟩
  | notify σ pend _ hp hwf _ ih =>
    refine ⟨ih.1, ?_⟩
    rw [MvccState.notify_notifiedLog]
    unfold commitLog
    split
    · exact ih.1
    · exact hwf
  | commit σ _ ih =>
    have hc : σ.commitPending.notifiedLog = σ.commitPending.log := by
      simp [MvccState.commitPending, MvccState.notifiedLog]
    have hl : LogWf σ.commitPending.log := by
      have h2 := ih.2
      simp only [MvccState.commitPending]
      unfold MvccState.notifiedLog at h2
      unfold commitLog
      cases hpd : σ.pending with
      | none => simpa [hpd] using ih.1
      | some p =>
        rw [hpd] at h2
        by_cases hp : p = []
        · simpa [hp] using ih.1
        · simpa [hp] using h2
    exact ⟨hl, hc ▸ hl⟩
  | compact σ r _ _ _ _ _ ih =>
    exact ih

/-- **A reachable state's history is well formed, its notified history too** (`reach_logWf.law`). -/
theorem reach_logWf (σ : MvccState) (h : MvccReachable σ) :
    LogWf' σ.log ∧ LogWf' σ.notifiedLog :=
  ⟨LogWf'.of_wf (reach_logWf_aux σ h).1, LogWf'.of_wf (reach_logWf_aux σ h).2⟩


/-- The invariant `reach_putsLe` follows from (S1b). -/
private theorem reach_putsLe_aux : ∀ σ : MvccState, MvccReachable σ →
    LogPutsLe etcdKeyMax σ.log ∧ LogPutsLe etcdKeyMax σ.notifiedLog := by
  intro σ h
  induction h with
  | start =>
    have : LogPutsLe etcdKeyMax mvccStart.log := LogPutsLe.empties _
    exact ⟨this, by simpa [MvccState.notifiedLog, mvccStart] using this⟩
  | notify σ pend _ hp _ hc ih =>
    refine ⟨ih.1, ?_⟩
    rw [MvccState.notify_notifiedLog]
    unfold commitLog
    split
    · exact ih.1
    · exact ih.1.snoc hc
  | commit σ _ ih =>
    have hc : σ.commitPending.notifiedLog = σ.commitPending.log := by
      simp [MvccState.commitPending, MvccState.notifiedLog]
    have hl : LogPutsLe etcdKeyMax σ.commitPending.log := by
      have h2 := ih.2
      simp only [MvccState.commitPending]
      unfold MvccState.notifiedLog at h2
      unfold commitLog
      cases hpd : σ.pending with
      | none => simpa [hpd] using ih.1
      | some p =>
        rw [hpd] at h2
        by_cases hp : p = []
        · simpa [hp] using ih.1
        · simpa [hp] using h2
    exact ⟨hl, hc ▸ hl⟩
  | compact σ r _ _ _ _ _ ih =>
    exact ih

/-- **A reachable state's puts are short** (S1b, 2026-11-17): every key and value its history and
its notified history put is at most `etcdKeyMax` bytes. -/
theorem reach_putsLe (σ : MvccState) (h : MvccReachable σ) :
    LogPutsLe etcdKeyMax σ.log ∧ LogPutsLe etcdKeyMax σ.notifiedLog :=
  reach_putsLe_aux σ h


end api
end mvcc
end EtcdGrove
end Perennial

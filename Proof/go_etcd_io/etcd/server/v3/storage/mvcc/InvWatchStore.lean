/-
The watchable store (`watchable_store.go`, `watchable_store_txn.go`): its lock invariant, the
stream channels' protocol and the watchers' ghost state. Lean-first; `notes/decisions.md`, "The
watchable store's concurrency (unit 3)".

**The model** (pure; `WatchModel.lean`). The events the watchers see of a revision `r` (`evsOfRevM`) are the
key-values its changes wrote (`changeKv`), made events as `End` does (`evOfKv`: a create
revision `0`, the key alone of a delete, is a `DELETE` at mod revision `r`); `watchEvents log r lo
hi` are the events of the revisions `[lo, hi)` of `log` whose key the range `r` holds, in
revision order; `filtered fs evs` keeps the events no filter predicate of `fs` drops.

**The history determines what a watcher was sent.** A watcher's events are stated over a log
`L` that is sealed (`idxSealed γ.idx L`, `evsWf`: a lower bound of the index's history, and
well formed): `histOf` determines the log (`histOf_prefix_log`), and two lower bounds are
comparable (`idxSealed_prefix`), so every such statement is about the one log, without any
lock. The writer seals its pending revision before it notifies (`idxWriter_seal`), so a
revision's events go on the channels with the seal of the log that commits it (not yet its
commit certificate, `idxCert`: unit W-M2b), and with the store's caller's certificate of that
log (`certOk`, which `End` takes before it notifies: `evLog`, unit W-M3; for etcd's server, the
KV model of a committed raft prefix).

**Per watcher** (`WatcherNames`, tied to its pointer by `watcherMeta`, a persistent element of
the store's ghost map `γ.wmeta`): `evs`, a monotone list of the events delivered (the batches,
unfiltered); `live`, a `dghostVar` `true` while the watcher is registered and not cancelled (half
the channel invariant's, the rest the lock invariant's: a sender proves the channel open with
it); the channel's names and the first revision `lo` the watcher watches from.

**Per channel** (`watchChanInv`, `inv watchN`, the cache's `InvWatcher` as template): the channel,
the log of every response sent (`RespM`, with the watcher sent for as ghost data), the consumer's
received prefix (half of `recv`, the other half the consumer's: `watchConsumer`), the values in
flight (with their events' `PrevKv` fields, owned: `respsPk`, k8s 7f-3b), the list of registered watchers (half of `regl`, the other half the stream's close right
`CR`, which the close deposits; every response sent is for one of them) and, per registered watcher, its deliveries: the segments of its delivered events, each
filtered by some predicate its filters implement (sent unless all its events were filtered
out), and whether it is live (an open channel) or cancelled (a closed channel has no live
watcher).

**The lock invariant** (`watchStoreInv s st γ q`, the resource of `s.mu`, at the fraction `q`
of the read side): the notified log `Lmu` (its certificate; `γ.wlog`, the lock's alone since
2026-11-06, until then half, the sole writer's the other), the two groups, the victim batches, every watcher's state
(the cancelled ones included: `cancelWatcher` reads `wa.ch`) and half of the states of the
victims out with the mover, the meta map's authority with the watcher budget (`watchBudget`:
the watchers with names and the unspent watch tokens below `2 ^ 63 - 3`), and per live watcher
its ghosts and the facts of its population (`memberRes`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchPos
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.StreamSteps
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchBatch
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchStream
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactNoDup
public import Perennial.Golang.Theory.Chan
public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Ghost.DGhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.MonoNat

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

instance watchResponseCountable [GooseExts] : Pos.Countable WatchResponse :=
  .ofInjective (fun r => Pos.Countable.encode (r.WatchID', r.Events', r.Revision', r.CompactRevision'))
    (by rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h; have h := Pos.encode_inj h; simp_all)

-- `WatchChanNames` (the channel's names): `InvWatchStream.lean` (unit W-M2).

/-- A watcher's ghost names (see the module docstring); `lo` is the first revision it watches. -/
structure WatcherNames where
  evs : GName
  live : GName
  wc : WatchChanNames
  lo : Nat
  /-- (W2 of `notes/watch-cut-plan.md`) a watch from now (start revision `0`): its first
  revision is the notified log's length at its registration, so within the notified log from then
  on (`WsState.srBelow`). Any other watcher's first revision is its start revision, which
  `progressIfSync`'s guard bounds (no progress notification below a watcher's start). -/
  now : Bool
  /-- (stage 2 of the mvcc API, 2026-11-05) the saved name of its filters' predicates
  (`api.savedFilters`, allocated at the registration): one predicate list per watcher, the
  stream's history's (`watcherFilters`) -/
  fg : GName

instance WatcherNames.countable : Pos.Countable WatcherNames :=
  .ofInjective (fun g => Pos.Countable.encode (g.evs, g.live, g.wc.ch.stateName, g.wc.ch.offerLockName,
      g.wc.ch.offerParkedPropName, g.wc.ch.offerParkedPredName, g.wc.ch.offerContinuationName,
      g.wc.ch.chanCap, g.wc.recv, g.wc.regl, g.wc.reg, g.wc.ids, g.wc.prog, g.wc.sentl, g.wc.regi,
      g.wc.rsn, g.wc.aev, g.wc.ans, g.wc.arcv, g.wc.arx, g.wc.acl, g.lo, g.now, g.fg))
    (by
      rintro ⟨a, b, ⟨⟨c1, c2, c3, c4, c5, c6⟩, d, e, f, i, j, k, k2, k3, a1, a2, a3, a4, a5⟩, g, g2,
          g3⟩
        ⟨a', b', ⟨⟨c1', c2', c3', c4', c5', c6'⟩, d', e', f', i', j', k', k2', k3', a1', a2', a3',
          a4', a5'⟩, g', g2', g3'⟩ h
      have h := Pos.encode_inj h
      simp_all)

/-- The watchable store's ghost names: the store's, the watchers' names (`wmeta`: a ghost map
from a watcher to its names, persistent elements), the notified log (`wlog`: half the lock
invariant's, half the sole writer's), and the lock invariant's state (`wst`: `ghostVar
WsState`, at the lock's fraction, so that two parts of the invariant agree on it); and the
owner's tag (`tag`: a ghost name the store's creator chooses, `newWatchableStore`'s `γtag`, of no
meaning to mvcc: the watch server records its auth mode under it, `auth.modeTag`, so that the
stream specification can name the mode at the store's names; the auth plan's A4, 2026-10-24). -/
structure WsNames where
  st : StoreNames
  wmeta : GName
  wlog : GName
  wst : GName
  /-- the watcher budget (`watchBudget`): a registration costs one token (`watchTok`) -/
  wt : GName
  /-- (D25) the released length: a monotone nat, the notified log's length under `s.mu`
  (`watchStoreInv`), bumped by `End` before it notifies the pending revision's events, so every
  delivered event's revision is below it (`relLb`, kept by `evsWf`) -/
  rel : GName
  /-- the owner's tag (see above): `newWatchableStore` takes it, states nothing of it -/
  tag : GName

/-! ## Channel states

`chanInflight` and `chanIsClosed` are the cache's (`InvWatcher`). -/

/-- **A watcher's first revision and its start revision** (pure): the first revision `lo` a
watcher of the range `r` watches from is its start revision, unless that is `0` ("now": then
`lo` is the length of the committed log at the registration, `watcherIs`). -/
def startLo (r : WatchRange) (lo : Nat) : Prop :=
  r.startRev ≠ W64 0 → lo = (sint.Z r.startRev).toNat

/-- A delivery of a watcher's events: the events it covers (unfiltered) and those kept. -/
abbrev Deliv := List EvM × List EvM

/-- A delivery is sent (as a response) unless all its events, not none, were filtered out
(`watcher.send`'s `!progressEvent && len(wr.Events) == 0`). -/
def Deliv.sent (d : Deliv) : Bool := d.1.isEmpty || !d.2.isEmpty

/-- The set of a list's elements, as a ghost map. -/
def regMap (L : List Loc) : GMap Loc Unit := L.foldr (fun w m => <[w := ()]> m) ∅

theorem regMap_lookup (L : List Loc) (w : Loc) : (regMap L !! w).isSome ↔ w ∈ L := by
  induction L with
  | nil => simp [regMap, GMap.lookup_empty]
  | cons x xs ih =>
    show ((<[x := ()]> (regMap xs)) !! w).isSome ↔ w ∈ x :: xs
    by_cases h : w = x
    · subst h; simp [GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm h), ih]; simp [h]

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The address of the watchable store's own `mu`. -/
abbrev wsMuAddr (s : Loc) : Loc := structFieldRef watchableStore go!"mu" s
/-- The address of the synced group. -/
abbrev syncedAddr (s : Loc) : Loc := structFieldRef watchableStore go!"synced" s
/-- The address of the unsynced group. -/
abbrev unsyncedAddr (s : Loc) : Loc := structFieldRef watchableStore go!"unsynced" s
/-- The address of the victims slice. -/
abbrev victimsAddr (s : Loc) : Loc := structFieldRef watchableStore go!"victims" s

end addrs

/-- The channel invariants' namespace. -/
def watchN : Namespace := (nroot .@ "mvcc") .@ "watch"

/-! ## The store's state record -/

/-- The lock invariant's abstract state: the notified log; the synced and unsynced members
(with their ranges); the states of the watchers under the lock (live and cancelled) and of the
victims out with the mover; every watcher's names; per live watcher, its delivered events and
delivery bound; the victims slice, its batch maps and their models. -/
structure WsState where
  Lmu : Log
  Ws : GMap Loc WatchRange
  Wu : GMap Loc WatchRange
  ST : GMap Loc WatcherSt
  Wo : GMap Loc WatcherSt
  M : GMap Loc WatcherNames
  E : GMap Loc (List EvM × Nat)
  vs : GoSlice
  vbs : List GoMap
  VB : List (GMap Loc EventBatch)

instance WatcherSt.countable : Pos.Countable WatcherSt :=
  .ofInjective (fun r => Pos.Countable.encode (r.minRev, r.victim, r.compacted, r.restore, r.ch))
    (by rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h; have h := Pos.encode_inj h; simp_all)

instance EventBatch.countable : Pos.Countable EventBatch :=
  .ofInjective (fun r => Pos.Countable.encode (r.evs, r.revs, r.moreRev))
    (by rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; have h := Pos.encode_inj h; simp_all)

instance WsState.countable : Pos.Countable WsState :=
  .ofInjective (fun σ => Pos.Countable.encode (σ.Lmu, σ.Ws, σ.Wu, σ.ST, σ.Wo, σ.M, σ.E, σ.vs, σ.vbs, σ.VB))
    (by
      rintro ⟨a, b, c, d, e, f, g, h, i, j⟩ ⟨a', b', c', d', e', f', g', h', i', j'⟩ hh
      have hh := Pos.encode_inj hh
      simp_all)

/-- The victim batch of `w`, if any. -/
def WsState.victimOf (σ : WsState) (w : Loc) : Option EventBatch := σ.VB.findSome? (· !! w)

/-- `w` is a live watcher under the lock: synced, unsynced or a victim, or (watches across a
compaction, 2026-11-01) compacted with its channel open (`chooseAll` sent it its compaction
response and deleted it from the unsynced group; it waits for its cancel, `cancelWatcher`'s
`compacted` arm). -/
def WsState.live (σ : WsState) (w : Loc) : Prop :=
  (σ.Ws !! w).isSome ∨ (σ.Wu !! w).isSome ∨ (σ.victimOf w).isSome ∨
    (σ.ST !! w).any (fun st => st.compacted && st.ch != null)

instance (σ : WsState) (w : Loc) : Decidable (σ.live w) := by unfold WsState.live; infer_instance

/-- The pure facts of the state: the populations are disjoint (a victim in one batch), the
live watchers have states, events and names, every watcher with names has a state (under the
lock or out), the states' flags are what the populations say, the victims out are flagged
victims with a channel, and a synced watcher is delivered at least up to the notified log and
its first revision. -/
structure WsOk (σ : WsState) : Prop where
  ws_wu : ∀ w, (σ.Ws !! w).isSome → σ.Wu !! w = none
  ws_v : ∀ w, (σ.Ws !! w).isSome → σ.victimOf w = none
  wu_v : ∀ w, (σ.Wu !! w).isSome → σ.victimOf w = none
  v_one : ∀ (i j : Nat) (B B' : GMap Loc EventBatch) (w : Loc), σ.VB[i]? = some B →
    σ.VB[j]? = some B' → (B !! w).isSome → (B' !! w).isSome → i = j
  live_st : ∀ w, σ.live w → (σ.ST !! w).isSome
  live_e : ∀ w, (σ.E !! w).isSome ↔ σ.live w
  st_m : ∀ w, (σ.ST !! w).isSome → (σ.M !! w).isSome
  wo_m : ∀ w, (σ.Wo !! w).isSome → (σ.M !! w).isSome
  m_st : ∀ w, (σ.M !! w).isSome → (σ.ST !! w).isSome ∨ (σ.Wo !! w).isSome
  wo_st : ∀ w, (σ.Wo !! w).isSome → σ.ST !! w = none
  wo_live : ∀ w, (σ.Wo !! w).isSome → ¬ σ.live w
  st_flags : ∀ w st, σ.ST !! w = some st →
    (st.compacted = true → (σ.Ws !! w) = none ∧ σ.victimOf w = none) ∧
    (σ.live w → (st.victim = true ↔ (σ.victimOf w).isSome)) ∧ (st.ch = null ↔ ¬ σ.live w)
  wo_flags : ∀ w st, σ.Wo !! w = some st →
    st.compacted = false ∧ st.victim = true ∧ st.ch ≠ null
  synced_d : ∀ w γw ed, (σ.Ws !! w).isSome → σ.M !! w = some γw → σ.E !! w = some ed →
    max γw.lo σ.Lmu.length ≤ ed.2

/-- **An unsynced watcher beyond the notified log is restoring** (D22 receiver epochs, S6,
2026-10-22): its `restore` flag is set (`watchableStore.Restore` sets it of every watcher it moves
from the synced group, whose `minRev` may be past the restored log: `chooseAll` then clears it
rather than panic, and `syncWatchers` moves it to the synced group in the same pass). Not a
`WsOk` field: `chooseAll`'s clearing breaks it inside `syncWatchers`' critical section. Until S6
`WsOk.st_flags` said no watcher restores. -/
def WsState.unsRst (σ : WsState) : Prop :=
  ∀ w st, (σ.Wu !! w).isSome → σ.ST !! w = some st →
    sint.Z st.minRev < σ.Lmu.length ∨ st.restore = true

/-- Every synced watcher is delivered at most up to `N`, or to its first revision (what the
sole writer's history says, before it seals: `End`). -/
def WsState.syncedBelow (σ : WsState) (N : Nat) : Prop :=
  ∀ w γw ed, (σ.Ws !! w).isSome → σ.M !! w = some γw → σ.E !! w = some ed →
    ed.2 ≤ N ∨ ed.2 ≤ γw.lo

/-- Every synced watcher is delivered at least up to `N` and its first revision. -/
def WsState.syncedAbove (σ : WsState) (N : Nat) : Prop :=
  ∀ w γw ed, (σ.Ws !! w).isSome → σ.M !! w = some γw → σ.E !! w = some ed → max γw.lo N ≤ ed.2

/-- Every victim, in a batch under the lock or out with the mover, has its `minRev` at most
`N`. -/
def WsState.vicBelow (σ : WsState) (N : Nat) : Prop :=
  (∀ w st, (σ.victimOf w).isSome → σ.ST !! w = some st → sint.Z st.minRev ≤ (N : Int)) ∧
  ∀ w st, σ.Wo !! w = some st → sint.Z st.minRev ≤ (N : Int)

/-- Every watch from now (`now`) has its first revision at most `N`. -/
def WsState.srBelow (σ : WsState) (N : Nat) : Prop :=
  ∀ w γw, σ.M !! w = some γw → γw.now = true → γw.lo ≤ N

/-- **The lock's state when `s.mu` is free** (unit W-K): every synced watcher is delivered at
most up to the notified log (or its first revision), every victim's `minRev` is at most the
notified log's length. (Not a `WsOk` field: inside `End`'s critical section `notify` delivers
the next revision before the commit extends the notified log.) -/
def WsState.settled (σ : WsState) : Prop := σ.syncedBelow σ.Lmu.length ∧ σ.vicBelow σ.Lmu.length

/-- A map whose keys are another's has at most as many entries. -/
theorem gmap_size_le_of_dom {V V' : Type} (m1 : GMap Loc V) (m2 : GMap Loc V')
    (h : ∀ k, (m1 !! k).isSome → (m2 !! k).isSome) : GMap.size m1 ≤ GMap.size m2 := by
  rw [GMap.size_eq_dom_list_length, GMap.size_eq_dom_list_length]
  refine (List.subperm_of_subset (GMap.nodup_dom_list m1) (fun k hk => ?_)).length_le
  rw [GMap.mem_dom_list] at hk ⊢
  exact h k hk

/-- The synced watchers have names. -/
theorem WsOk.ws_size {σ : WsState} (h : WsOk σ) : GMap.size σ.Ws ≤ GMap.size σ.M :=
  gmap_size_le_of_dom _ _ fun w hw => h.st_m w (h.live_st w (Or.inl hw))

/-- The unsynced watchers have names. -/
theorem WsOk.wu_size {σ : WsState} (h : WsOk σ) : GMap.size σ.Wu ≤ GMap.size σ.M :=
  gmap_size_le_of_dom _ _ fun w hw => h.st_m w (h.live_st w (Or.inr (Or.inl hw)))

/-- A batch list with a batch that holds `w` finds one for it. -/
theorem findSome_isSome_of_mem {B : GMap Loc EventBatch} {l : List (GMap Loc EventBatch)} {w : Loc}
    (hB : B ∈ l) (hw : (B !! w).isSome) : (l.findSome? (· !! w)).isSome := by
  induction l with
  | nil => cases hB
  | cons x xs ih =>
    rw [List.findSome?_cons]
    rcases List.mem_cons.1 hB with rfl | h
    · cases h' : B !! w with
      | none => rw [h'] at hw; cases hw
      | some _ => simp
    · cases h' : x !! w with
      | none => exact ih h
      | some _ => simp

section reprs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-! ## Filters -/

/-- The filter `f` (a `FilterFunc`) decides the predicate `p` on events. -/
def filterSpec (f : GoFunc) (p : EvM → Bool) : IProp GF :=
  iprop(□ ∀ (e : Loc) (ev : EvM),
    {{ evRd e ev }} (App (Val #f) (Val #e)) {{ (b : Bool), RET #b; ⌜b = p ev⌝ }})

instance filterSpec_persistent (f : GoFunc) (p : EvM → Bool) :
    Persistent (filterSpec (GF := GF) f p) := by
  unfold filterSpec; infer_instance

/-- The filters `fcs` (a slice, read-only for good) implement the predicates `fs`. -/
def filtersImpl (fcs : GoSlice) (fs : List (EvM → Bool)) : IProp GF :=
  iprop(∃ fps : List GoFunc, fcs ↦*□ fps ∗ ⌜fps.length = fs.length⌝ ∗
    [∗list] x ∈ fps.zip fs, filterSpec x.1 x.2)

instance filtersImpl_persistent (fcs : GoSlice) (fs : List (EvM → Bool)) :
    Persistent (filtersImpl (GF := GF) fcs fs) := by
  unfold filtersImpl; infer_instance

/-- The filters `fcs` implement some predicates. -/
def filtersOk (fcs : GoSlice) : IProp GF := iprop(∃ fs, filtersImpl fcs fs)

instance filtersOk_persistent (fcs : GoSlice) : Persistent (filtersOk (GF := GF) fcs) := by
  unfold filtersOk; infer_instance

/-- **A registered watcher's filters** (persistent; stage 2 of the mvcc API, 2026-11-05): the
filters `fcs` implement the predicates saved under the watcher's name `γw.fg` (the registration's
choice), so that every delivery to it is filtered by the same predicates. -/
def watcherFilters (γw : WatcherNames) (fcs : GoSlice) : IProp GF :=
  iprop(∃ fs, filtersImpl fcs fs ∗ api.savedFilters γw.fg fs)

instance watcherFilters_persistent (γw : WatcherNames) (fcs : GoSlice) :
    Persistent (watcherFilters (GF := GF) γw fcs) := by
  unfold watcherFilters; infer_instance

theorem watcherFilters_ok (γw : WatcherNames) (fcs : GoSlice) :
    watcherFilters (GF := GF) γw fcs ⊢ filtersOk fcs := by
  unfold watcherFilters filtersOk
  iintro ⟨%fs, #H, -⟩
  iexists fs; iexact H

/-! ## Responses -/

/-- The `WatchResponse` value `v` is the response `r`: its id, revision and compaction revision,
its events a read-only slice of `r`'s events (`evRd` each: their fields but `PrevKv`, which the
response owns, `respPk`). -/
def respIs (v : WatchResponse) (r : RespM) : IProp GF :=
  iprop(⌜v.WatchID' = r.id ∧ v.Revision' = r.rev ∧ v.CompactRevision' = r.compactRev⌝ ∗
    ∃ ps : List Loc, v.Events' ↦*□ ps ∗ ⌜ps.length = r.evs.length⌝ ∗
      [∗list] x ∈ ps.zip r.evs, evRd x.1 x.2)

instance respIs_persistent (v : WatchResponse) (r : RespM) : Persistent (respIs (GF := GF) v r) := by
  unfold respIs; infer_instance

/-- **The `PrevKv` fields of the response `v`'s events, owned** (k8s 7f-3b): the watcher's copies'
(`evPk`), which the channel hands to the receiver with the response. -/
def respPk (v : WatchResponse) (r : RespM) : IProp GF :=
  iprop(∃ ps : List Loc, v.Events' ↦*□ ps ∗ [∗list] x ∈ ps.zip r.evs, evPk x.1 x.2)

/-- A response without events owns nothing. -/
theorem respPk_nil (v : WatchResponse) (r : RespM) (h : r.evs = []) (ps : List Loc) :
    (v.Events' ↦*□ ps : IProp GF) ⊢ respPk v r := by
  iintro #Hs
  iunfold respPk
  iexists ps
  iframe Hs
  rw [h, List.zip_nil_right]
  iapply BigSepL.bigSepL_nil.2; iempintro

/-- The in-flight responses' `PrevKv` fields (the channel invariant's). -/
def respsPk (vs : List WatchResponse) (rs : List RespM) : IProp GF :=
  iprop([∗list] x ∈ vs.zip rs, respPk x.1 x.2)

/-- The values `vs` are the responses `rs`, pointwise. -/
def respsIs (vs : List WatchResponse) (rs : List RespM) : IProp GF :=
  iprop(⌜vs.length = rs.length⌝ ∗
    □ (∀ (i : Nat) (v : WatchResponse) (r : RespM), ⌜vs[i]? = some v⌝ -∗ ⌜rs[i]? = some r⌝ -∗
      respIs v r))

instance respsIs_persistent (vs : List WatchResponse) (rs : List RespM) :
    Persistent (respsIs (GF := GF) vs rs) := by
  unfold respsIs; infer_instance

/-- What a response says, for good: its revision is at or above its events', a response with
events carries its watcher's id, and (watches across a compaction, 2026-11-01) a compaction
response (`compactRev ≠ 0`, `chooseAll`'s) has no events, carries its watcher's own id (never
`-1`) and no revision (Go leaves `Revision` unset). Margin: the code also gives
`minRev < compactRev ≤ curRev` for the watcher's `minRev` at the choice; no client needs it. -/
def respOk (r : RespM) : IProp GF :=
  iprop(⌜∀ ev ∈ r.evs, sint.Z ev.kv.modRev ≤ sint.Z r.rev⌝ ∗
    ∃ (rr : WatchRange) (fcs : GoSlice), watcherFixed r.w rr fcs ∗
      ⌜(r.evs ≠ [] → r.id = rr.id) ∧ (r.id = rr.id ∨ r.id = W64 (-1)) ∧
        (r.compactRev ≠ W64 0 → r.evs = [] ∧ r.id = rr.id ∧ r.id ≠ W64 (-1) ∧ r.rev = W64 0)⌝)

instance respOk_persistent (r : RespM) : Persistent (respOk (GF := GF) r) := by
  unfold respOk; infer_instance

/-! ## Per watcher -/

/-- The watcher `w`'s ghost names (persistent). -/
def watcherMeta (γ : WsNames) (w : Loc) (γw : WatcherNames) : IProp GF :=
  ghostMapElem γ.wmeta w DFrac.discard γw

instance watcherMeta_persistent (γ : WsNames) (w : Loc) (γw : WatcherNames) :
    Persistent (watcherMeta (GF := GF) γ w γw) := by
  unfold watcherMeta; infer_instance

/-- Two metas of a watcher agree (moved from `watcher__send.lean`, unit W-M2). -/
theorem watcherMeta_agree (γ : WsNames) (w : Loc) (γw γw' : WatcherNames) :
    ⊢ watcherMeta (GF := GF) γ w γw -∗ watcherMeta γ w γw' -∗ ⌜γw = γw'⌝ := by
  unfold watcherMeta
  iintro H1 H2
  iapply ghostMapElem_agree $$ H1 H2

/-- The watcher was cancelled (persistent). -/
def cancelled (γw : WatcherNames) : IProp GF := dghostVar γw.live DFrac.discard false

instance cancelled_persistent (γw : WatcherNames) : Persistent (cancelled (GF := GF) γw) := by
  unfold cancelled; infer_instance

/-- **A watched log** (persistent; unit W-M3): sealed (`idxSealed`: the index's history has it,
and it is well formed) and certified by the store's caller (`certOk`: the writer's `End` takes the
certificate of the log it commits before it notifies, `certOkNext`, and the store keeps the
committed log's, `revMuInv`). The certificate is what makes a watch event's revision reached in
the server's model (`etcdReached`: a certified log is the KV model of a committed raft log).
(Stage 2 of the mvcc API, 2026-11-05) its changes fewer than `2 ^ 48` (the receipt against a
store's bound on the receipts, `isStore`'s `Hrb`), so its events are positive (`evLog_pos`); and
a lower bound of the API's notified log (`api.nlLb`: the history the API's client was told of has
it), so that every send's bounds and every watcher's delivery are over one history
(`evLog_nlLb`). -/
def evLog (γ : StoreNames) (L : Log) : IProp GF :=
  iprop(idxSealed γ.idx L ∗ certOk γ L ∗ ⌜logCh L < 2 ^ 48⌝ ∗ api.nlLb γ.api L)

instance evLog_persistent (γ : StoreNames) (L : Log) : Persistent (evLog (GF := GF) γ L) := by
  unfold evLog; infer_instance

/-- **No revision of the logs a watch reads writes a key twice** (persistent; watches across a
compaction, 2026-11-01): every watched log (`evLog`) changes each key at most once per revision.
Compaction at a revision that writes a key twice keeps only the later change
(`issues/etcd-compaction-delete-then-put.md`, `issues/etcd-txn-check-intervals-sibling.md`), so a
watch from that revision would miss the earlier one. -/
def noDupKeys (γ : StoreNames) : IProp GF :=
  iprop(□ ∀ log : Log, evLog γ log ={⊤}=∗ ⌜oneChangePerKey log⌝)

instance noDupKeys_persistent (γ : StoreNames) : Persistent (noDupKeys (GF := GF) γ) := by
  unfold noDupKeys; infer_instance

/-- **What a watcher's registration needs of the store** (the create token's; watches across a
compaction, 2026-11-01, `notes/watch-compaction-plan.md`): the store never compacts
(`noCompactor`), or no revision of the logs a watch reads writes a key twice (`noDupKeys`). Until
then the first alone (M2's F1, no watchers in compaction mode). -/
def watchNoDup (γ : StoreNames) : IProp GF := iprop(noCompactor γ ∨ noDupKeys γ)

instance watchNoDup_persistent (γ : StoreNames) : Persistent (watchNoDup (GF := GF) γ) := by
  unfold watchNoDup; infer_instance

theorem evLog_sealed (γ : StoreNames) (L : Log) : evLog (GF := GF) γ L ⊢ idxSealed γ.idx L := by
  unfold evLog; iintro ⟨#H, -⟩; iexact H

theorem evLog_certOk (γ : StoreNames) (L : Log) : evLog (GF := GF) γ L ⊢ certOk γ L := by
  unfold evLog; iintro ⟨-, #H, -⟩; iexact H

/-- A sealed, certified log the API notified is watched (the receipts' bound at most `2 ^ 48`). -/
theorem evLog_of_sealed (γ : StoreNames) (L : Log) (hrb : receiptBound GF ≤ 2 ^ 48) :
    idxSealed (GF := GF) γ.idx L ∗ certOk γ L ∗ api.nlLb γ.api L ⊢ evLog γ L := by
  unfold evLog
  iintro ⟨#Hs, #Hok, #Hn⟩
  ihave %h := idxSealed_small _ _ $$ Hs
  iframe Hs Hok Hn
  ipureintro; omega

/-- A committed log the caller certified and the API notified is watched (the receipts' bound at
most `2 ^ 48`). -/
theorem evLog_of_cert (γ : StoreNames) (L : Log) (hrb : receiptBound GF ≤ 2 ^ 48) :
    idxCert (GF := GF) γ.idx L ∗ certOk γ L ∗ api.nlLb γ.api L ⊢ evLog γ L := by
  iintro ⟨#Hc, #Hok, #Hn⟩
  ihave #Hs := idxCert_sealed _ _ $$ Hc
  iapply evLog_of_sealed γ L hrb $$ [$Hs $Hok $Hn]

/-- **A watched log is a lower bound of the API's notified log.** -/
theorem evLog_nlLb (γ : StoreNames) (L : Log) : evLog (GF := GF) γ L ⊢ api.nlLb γ.api L := by
  unfold evLog; iintro ⟨-, -, -, #H⟩; iexact H

/-- **A watched log's events are positive** (`WatchPos.lean`). -/
theorem evLog_pos (γ : StoreNames) (L : Log) :
    evLog (GF := GF) γ L ⊢ ⌜∀ (r : WatchRange) (lo hi : Nat), ∀ ev ∈ watchEvents L r lo hi, evPos ev⌝ := by
  unfold evLog idxSealed
  iintro ⟨⟨-, %h, -⟩, -, %hc, -⟩
  ipureintro
  intro r lo hi
  exact watchEvents_pos L h.1.getD_zero h.2.1 (by omega) r lo hi

/-- Two watched logs are in prefix order. -/
theorem evLog_cmp (γ : StoreNames) (L L' : Log) :
    ⊢ evLog (GF := GF) γ L -∗ evLog γ L' -∗ ⌜L <+: L' ∨ L' <+: L⌝ := by
  iintro #H1 #H2
  ihave #H1' := evLog_sealed γ L $$ H1
  ihave #H2' := evLog_sealed γ L' $$ H2
  iapply idxSealed_cmp $$ H1' H2'

/-- The empty log is watched. -/
theorem evLog_nil (γ : StoreNames) : ⊢ |==> evLog (GF := GF) γ [] := by
  imod idxSealed_nil (GF := GF) γ.idx with #H
  imod monoListLbOwn_nil (GF := GF) (A := List Change) γ.api.nl with #Hn
  imodintro
  unfold evLog certOk api.nlLb
  iframe H Hn
  isplitl
  · ileft; ipureintro; simp
  · ipureintro; simp [logCh]

/-- **The store had released `n` revisions** (persistent; D25): a lower bound of `γ.rel`, the
notified log's length under `s.mu`, which `End` bumps before it notifies a revision's events. A
log whose events a watcher was delivered is released (`evsWf`). -/
def relLb (γ : WsNames) (n : Nat) : IProp GF := monoNatLbOwn γ.rel n

instance relLb_persistent (γ : WsNames) (n : Nat) : Persistent (relLb (GF := GF) γ n) := by
  unfold relLb; infer_instance

/-- **A watcher from `lo` is past its exactness condition** (persistent; per watcher, 2026-11-05:
`notes/mvcc-api-invariants.md` §4.4): a notified log `N` (a lower bound of the API's notified
log) and a compaction revision `c` (the API's lower bound) such that `N`'s revisions `[lo, c]`
change a key twice (`¬ onceUpTo N lo c`). Both only grow, so it holds for good: the watch
guarantee (`wsRecvOk`) states nothing more of the watcher's events. Made by `syncWatchers` when
it reads a watcher's events from the compaction revision `c` and revision `c` changes a key twice
(the backend kept only its last change, `nonissues/etcd-mvcc-watch-compact-rev-subrev-lost.md`). -/
def doomed (γ : WsNames) (lo : Nat) : IProp GF :=
  iprop(∃ (N : Log) (c : Int), api.nlLb γ.st.api N ∗ api.crevAtLeast γ.st.api c ∗
    ⌜¬ api.onceUpTo N lo c⌝)

instance doomed_persistent (γ : WsNames) (lo : Nat) : Persistent (doomed (GF := GF) γ lo) := by
  unfold doomed; infer_instance

/-- The events `evs` are the range's of the revisions `[lo, d)` of a watched log (`evLog`:
sealed and certified; persistent; `d` past the log only for an empty range), or the watcher is
past its exactness condition (`doomed`; per watcher, 2026-11-05: until then exact under the
create token's `watchNoDup`), its events then of revisions from `lo` on (none unless `lo < d`)
and positive (`evPos`: a sub-list of a watched log's, `WatchPos.lean`), a sub-list of the range's
of `[lo, d)` of the watched log (#81 (e1): `syncWatchers`' read from the compaction revision keeps
some of them, in order). -/
def evsWf (γ : WsNames) (r : WatchRange) (lo : Nat) (evs : List EvM) (d : Nat) : IProp GF :=
  iprop(∃ L : Log, evLog γ.st L ∗ relLb γ L.length ∗ ⌜d ≤ L.length ∨ d ≤ lo⌝ ∗
    (⌜evs = watchEvents L r lo d⌝ ∨
      (doomed γ lo ∗ ⌜(evs ≠ [] → lo < d) ∧ (∀ ev ∈ evs, evPos ev) ∧
        List.Sublist evs (watchEvents L r lo d)⌝)))

instance evsWf_persistent (γ : WsNames) (r : WatchRange) (lo : Nat) (evs : List EvM) (d : Nat) :
    Persistent (evsWf (GF := GF) γ r lo evs d) := by
  unfold evsWf; infer_instance

/-- An exact `evsWf`. -/
theorem evsWf_exact (γ : WsNames) (r : WatchRange) (lo : Nat) (evs : List EvM) (d : Nat) (L : Log)
    (h : evs = watchEvents L r lo d ∧ (d ≤ L.length ∨ d ≤ lo)) :
    evLog (GF := GF) γ.st L ∗ relLb γ L.length ⊢ evsWf γ r lo evs d := by
  iintro ⟨#HL, #Hr⟩
  unfold evsWf
  iexists L
  iframe HL Hr
  isplitr
  · ipureintro; exact h.2
  · ileft; ipureintro; exact h.1

/-- A doomed `evsWf` (any events of revisions from `lo` on). -/
theorem evsWf_doomed (γ : WsNames) (r : WatchRange) (lo : Nat) (evs : List EvM) (d : Nat) (L : Log)
    (h : d ≤ L.length ∨ d ≤ lo) (hne : evs ≠ [] → lo < d) (hpos : ∀ ev ∈ evs, evPos ev)
    (hsub : List.Sublist evs (watchEvents L r lo d)) :
    evLog (GF := GF) γ.st L ∗ relLb γ L.length ∗ doomed γ lo ⊢ evsWf γ r lo evs d := by
  iintro ⟨#HL, #Hr, #Hd⟩
  unfold evsWf
  iexists L
  iframe HL Hr
  isplitr
  · ipureintro; exact h
  · iright; iframe Hd; ipureintro; exact ⟨hne, hpos, hsub⟩

/-- Equal lists are sublists. -/
theorem sublist_of_eq {α : Type} {l l' : List α} (h : l = l') : List.Sublist l l' := h ▸ List.Sublist.refl l

/-- An exactness disjunct carried along an implication. -/
theorem exactOr_mono (γ : WsNames) (lo : Nat) {P Q : Prop} (h : P → Q) :
    (⌜P⌝ ∨ doomed (GF := GF) γ lo) ⊢ ⌜Q⌝ ∨ doomed γ lo := by
  iintro (%hp | #Hd)
  · ileft; ipureintro; exact h hp
  · iright; iexact Hd

/-- `evsWf`'s exactness disjunct carried along an implication (the doomed side's revisions). -/
theorem evsExactOr_mono (γ : WsNames) (lo : Nat) {P Q : Prop} {e e' : List EvM} {d d' : Nat}
    {S S' : List EvM}
    (h : P → Q) (hd : (e ≠ [] → lo < d) ∧ (∀ ev ∈ e, evPos ev) ∧ List.Sublist e S →
      (e' ≠ [] → lo < d') ∧ (∀ ev ∈ e', evPos ev) ∧ List.Sublist e' S') :
    (⌜P⌝ ∨ (doomed (GF := GF) γ lo ∗ ⌜(e ≠ [] → lo < d) ∧ (∀ ev ∈ e, evPos ev) ∧ List.Sublist e S⌝)) ⊢
      ⌜Q⌝ ∨ (doomed γ lo ∗ ⌜(e' ≠ [] → lo < d') ∧ (∀ ev ∈ e', evPos ev) ∧ List.Sublist e' S'⌝) := by
  iintro (%hp | ⟨#Hd, %hn⟩)
  · ileft; ipureintro; exact h hp
  · iright; iframe Hd; ipureintro; exact hd hn

/-- A watched log's events from `lo` are of revisions from `lo` on. -/
theorem watchEvents_ne_lo (L : Log) (r : WatchRange) (lo d : Nat) (h : watchEvents L r lo d ≠ []) :
    lo < d := by
  refine Classical.byContradiction fun hc => h (watchEvents_empty L r (by omega))

/-- An `evsWf`'s events are of revisions from `lo` on (exact or doomed). -/
theorem evsWf_ne_lo (γ : WsNames) (r : WatchRange) (lo : Nat) (evs : List EvM) (d : Nat) :
    evsWf (GF := GF) γ r lo evs d ⊢ ⌜evs ≠ [] → lo < d⌝ := by
  unfold evsWf
  iintro ⟨%L, -, -, -, (%he | ⟨-, %hn⟩)⟩
  · ipureintro; intro hne; rw [he] at hne; exact watchEvents_ne_lo L r lo d hne
  · ipureintro; exact hn.1

/-- **An `evsWf`'s events are positive** (exact: a watched log's, `evLog_pos`; doomed: recorded). -/
theorem evsWf_pos (γ : WsNames) (r : WatchRange) (lo : Nat) (evs : List EvM) (d : Nat) :
    evsWf (GF := GF) γ r lo evs d ⊢ ⌜∀ ev ∈ evs, evPos ev⌝ := by
  unfold evsWf
  iintro ⟨%L, #HL, -, -, (%he | ⟨-, %hn⟩)⟩
  · ihave %hp := evLog_pos γ.st L $$ HL
    ipureintro; rw [he]; exact hp r lo d
  · ipureintro; exact hn.2.1

/-- **An `evsWf`'s events are a sublist of the range's of a watched log** (#81 (e1); at a log at least
`d` long: exact, equal; doomed, recorded). -/
theorem evsWf_sub_at (γ : WsNames) (r : WatchRange) (lo : Nat) (evs : List EvM) (m : Nat) (C : Log)
    (hm : m ≤ C.length) :
    evsWf (GF := GF) γ r lo evs m ∗ evLog γ.st C ⊢ ⌜List.Sublist evs (watchEvents C r lo m)⌝ := by
  unfold evsWf
  iintro ⟨⟨%L, #HL, -, %Hb, #He⟩, #HC⟩
  ihave %hcmp := evLog_cmp γ.st L C $$ HL HC
  have heq : watchEvents L r lo m = watchEvents C r lo m := watchEvents_cmp hcmp r Hb (Or.inl hm)
  icases He with (%he | ⟨-, %hn⟩)
  · ipureintro; exact sublist_of_eq (he.trans heq)
  · ipureintro; rw [← heq]; exact hn.2.2

/-- Every prefix of the deliveries `D` ends at a revision (persistent): its events, concatenated,
are the range's of the revisions `[lo, d')` of a log the index's history has, for some `d'` (a
delivery is the events of whole revisions: `notify` sends one revision's, `syncWatchers` those
of `[minRev, maxRev)` or up to `moreRev`), so a client that received a prefix of the deliveries
knows up to which revision it has every event. -/
def delivsCut (γ : WsNames) (r : WatchRange) (lo : Nat) (D : List Deliv) : IProp GF :=
  iprop(□ ∀ k : Nat, ⌜k ≤ D.length⌝ -∗
    ∃ d' : Nat, evsWf γ r lo ((D.take k).map Prod.fst).flatten d')

instance delivsCut_persistent (γ : WsNames) (r : WatchRange) (lo : Nat) (D : List Deliv) :
    Persistent (delivsCut (GF := GF) γ r lo D) := by
  unfold delivsCut; infer_instance

/-- A registered watcher's part of its channel's invariant (`closed`: the channel's state is
closed; `sent`: the responses sent on it): half its delivered events, its deliveries (their
events, in order, are the delivered ones; the sent ones are the responses sent for it, in
order; each filtered by predicates its filters implement; each prefix of them ending at a
revision, `delivsCut`), what they are of the log, and its live half, or cancelled (a closed
channel has no live watcher). -/
def chanWatcher (γ : WsNames) (γc : WatchChanNames) (closed : Bool) (sent : List RespM)
    (w : Loc) : IProp GF :=
  iprop(∃ (γw : WatcherNames) (r : WatchRange) (fcs : GoSlice) (evsw : List EvM)
      (D : List Deliv) (d : Nat),
    watcherMeta γ w γw ∗ ⌜γw.wc = γc⌝ ∗ ⌜startLo r γw.lo⌝ ∗ watcherFixed w r fcs ∗
    monoListAuthOwn γw.evs (1 : Qp).half evsw ∗
    ⌜(D.map Prod.fst).flatten = evsw ∧
      (sent.filter (fun x => decide (x.w = w))).map RespM.evs = (D.filter Deliv.sent).map Prod.snd⌝ ∗
    □ (([∗list] dl ∈ D, ∃ fs, filtersImpl fcs fs ∗ api.savedFilters γw.fg fs ∗
        ⌜dl.2 = filtered fs dl.1⌝) ∗
      delivsCut γ r γw.lo D) ∗
    evsWf γ r γw.lo evsw d ∗
    ((⌜closed = false⌝ ∗ dghostVar γw.live (DFrac.own (1 : Qp).half) true) ∨ cancelled γw))

/-- **What the channel knows of a watcher registered on it** (persistent; unit W-M2): its fixed
range's id is one the channel's stream assigned to it (`chanIdAssigned`, made at the
registration by the stream's callback, `isWatchable`), and not `-1`. -/
def chanRegFact (γc : WatchChanNames) (w : Loc) : IProp GF :=
  iprop(∃ (rr : WatchRange) (fcs : GoSlice), watcherFixed w rr fcs ∗ chanIdAssigned γc rr.id w ∗
    ⌜rr.id ≠ W64 (-1)⌝)

instance chanRegFact_persistent (γc : WatchChanNames) (w : Loc) :
    Persistent (chanRegFact (GF := GF) γc w) := by
  unfold chanRegFact; infer_instance

/-- **A watcher registered on the channel is in the stream's history** (persistent; 2026-11-05,
the sends' premises): its names, its fixed range, and the registration of its range's id with its
range, filters' name and first revision (`chanRegTok`, minted by `watch_register` right after the
registration callback appended it). What a sender of its responses needs for `factAgree`. -/
def chanRegW (γ : WsNames) (γc : WatchChanNames) (w : Loc) : IProp GF :=
  iprop(∃ (γw : WatcherNames) (r : WatchRange) (fcs : GoSlice), watcherMeta γ w γw ∗
    watcherFixed w r fcs ∗ chanRegTok γc r.id r γw.fg γw.lo)

instance chanRegW_persistent (γ : WsNames) (γc : WatchChanNames) (w : Loc) :
    Persistent (chanRegW (GF := GF) γ γc w) := by
  unfold chanRegW; infer_instance

/-- **What a response covers** (persistent; unit W-K, K1b): for every watcher `w'` it covers
(`x.cov`), on this channel, the responses sent for `w'` before it (`pre`, the sent list before
`x`) are its deliveries `D`'s sent ones, and `D`'s events are the range's of the revisions
`[lo, d)` of a watched log, with `d` past `x`'s revision: `w'` has received every event of its
range up to `x.rev`. -/
def covFact (γ : WsNames) (γc : WatchChanNames) (pre : List RespM) (w' : Loc) (rev : w64) :
    IProp GF :=
  iprop(∃ (γw : WatcherNames) (r : WatchRange) (fcs : GoSlice) (D : List Deliv) (L : Log) (d : Nat),
    watcherMeta γ w' γw ∗ ⌜γw.wc = γc⌝ ∗ watcherFixed w' r fcs ∗ evLog γ.st L ∗
    □ (∀ dl : Deliv, ⌜dl ∈ D⌝ -∗ ∃ fs, filtersImpl fcs fs ∗ api.savedFilters γw.fg fs ∗
      ⌜dl.2 = filtered fs dl.1⌝) ∗
    (⌜(D.map Prod.fst).flatten = watchEvents L r γw.lo d⌝ ∨ doomed γ γw.lo) ∗
    ⌜(pre.filter (fun y => decide (y.w = w'))).map RespM.evs = (D.filter Deliv.sent).map Prod.snd ∧
      (d ≤ L.length ∨ d ≤ γw.lo) ∧
      sint.Z rev + 1 ≤ (d : Int) ∧ ((d : Int) ≤ sint.Z rev + 1 ∨ d ≤ γw.lo) ∧
      startLo r γw.lo ∧ (γw.lo : Int) ≤ sint.Z rev + 1⌝)

instance covFact_persistent (γ : WsNames) (γc : WatchChanNames) (pre : List RespM) (w' : Loc)
    (rev : w64) : Persistent (covFact (GF := GF) γ γc pre w' rev) := by
  unfold covFact; infer_instance

/-- **A watcher cancelled by its stream's client** (persistent; K1b; 2026-11-05, the stream's
history): its fixed range's id was cancelled in the stream's history (`chanCancelTok`). -/
def rsnW (γc : WatchChanNames) (w : Loc) : IProp GF :=
  iprop(∃ (r : WatchRange) (fcs : GoSlice), watcherFixed w r fcs ∗ chanCancelTok γc r.id)

/-- The completeness of a response of id `-1` (K1b): every watcher registered on the channel when
it was sent (`x.regs`) is covered, or cancelled for its reason; and it has no events and its
revision is at least `1` (so the client broadcasts it: `IsProgressNotify`). -/
def respCompl (γc : WatchChanNames) (x : RespM) : IProp GF :=
  iprop(⌜x.id ≠ W64 (-1)⌝ ∨
    ((□ ∀ w : Loc, ⌜w ∈ x.regs⌝ -∗ ⌜w ∈ x.cov⌝ ∨ rsnW γc w) ∗ ⌜1 ≤ sint.Z x.rev ∧ x.evs = []⌝))

instance respCompl_persistent (γc : WatchChanNames) (x : RespM) :
    Persistent (respCompl (GF := GF) γc x) := by
  unfold respCompl; infer_instance

/-- **The store had notified `L` (at least)** (persistent; unit W-K): a lower bound of the
notified log (`γ.wlog` is a monotone list, half the lock's, half the sole writer's). -/
def notifiedLb (γ : WsNames) (L : Log) : IProp GF := monoListLbOwn γ.wlog L

instance notifiedLb_persistent (γ : WsNames) (L : Log) : Persistent (notifiedLb (GF := GF) γ L) := by
  unfold notifiedLb; infer_instance

/-- A fraction of the notified log's authority, at `L` (not empty: the store's log has its first
revisions; a compaction response's revision `0` is below it), lent (`watcher.send` for a progress
response, K2e-5), or nothing. -/
def notifiedLent (γ : WsNames) : Option (Qp × Log) → IProp GF
  | some (q, L) => iprop(monoListAuthOwn γ.wlog q L ∗ ⌜L ≠ []⌝)
  | none => iprop(True)

theorem notifiedLent_none (γ : WsNames) : ⊢ notifiedLent (GF := GF) γ none := by
  unfold notifiedLent; itrivial

/-- **A compaction revision `c` the store permits** (persistent): its compaction permit
(`crevPermAt`, C3's store law) and (stage 2 of the mvcc API, 2026-11-05) a lower bound of the
API's compaction revision (`api.crevAtLeast`: a compaction response's revision at most the
store's, §4.5; `syncWatchers` reads both under `s.revMu`). -/
def cmpPerm (γ : WsNames) (c : Int) : IProp GF :=
  iprop(crevPermAt γ.st c ∗ api.crevAtLeast γ.st.api c)

instance cmpPerm_persistent (γ : WsNames) (c : Int) : Persistent (cmpPerm (GF := GF) γ c) := by
  unfold cmpPerm; infer_instance

/-- **A compaction response's revision is permitted** (C3's store law, 2026-11-02): none, or a
positive revision the store's compaction permit holds of (`crevPermAt`; `syncWatchers` reads it
with the revision under `s.revMu`). -/
def cmpPermOf (γ : WsNames) (x : RespM) : IProp GF :=
  iprop(⌜x.compactRev = W64 0⌝ ∨ (⌜0 < sint.Z x.compactRev⌝ ∗ cmpPerm γ (sint.Z x.compactRev)))

instance cmpPermOf_persistent (γ : WsNames) (x : RespM) :
    Persistent (cmpPermOf (GF := GF) γ x) := by
  unfold cmpPermOf; infer_instance

/-- **The revision `rev` is one of the API's notified log** (persistent; stage 2 of the mvcc API,
2026-11-05): a lower bound of it (`api.nlLb`) past `rev`. What every response but a compaction
response is sent with (`respRev`): its watch guarantee's `rev < |σ.notifiedLog|`. -/
def revApi (γ : WsNames) (rev : w64) : IProp GF :=
  iprop(∃ N : Log, api.nlLb γ.st.api N ∗ ⌜sint.nat rev < N.length⌝)

instance revApi_persistent (γ : WsNames) (rev : w64) : Persistent (revApi (GF := GF) γ rev) := by
  unfold revApi; infer_instance

/-- **An event-less response's revision** (K2e-5): the notified log's last when it was sent, so
at least every earlier event-less response's on the channel (`pre`). (Only `progressIfSync` sends
one: a victim's batch has events.) A compaction response (watches across a compaction,
2026-11-01) claims no revision: its own (`0`, unset) is at or below every other's. Every response's
compaction revision is permitted (`cmpPermOf`, C3's store law: outside the disjunction, which a
compaction response may satisfy by its second disjunct). (Stage 2 of the mvcc API, 2026-11-05)
a response's revision but a compaction response's is one of the API's notified log (`revApi`). -/
def respRev (γ : WsNames) (pre : List RespM) (x : RespM) : IProp GF :=
  iprop((⌜x.evs ≠ []⌝ ∨ (∃ L : Log, notifiedLb γ L ∗
    ⌜sint.Z x.rev + 1 = (L.length : Int) ∧ ∀ y ∈ pre, y.evs = [] → sint.Z y.rev ≤ sint.Z x.rev⌝) ∨
    ⌜x.compactRev ≠ W64 0 ∧ x.rev = W64 0⌝) ∗ cmpPermOf γ x ∗
    (⌜x.compactRev ≠ W64 0⌝ ∨ revApi γ x.rev))

instance respRev_persistent (γ : WsNames) (pre : List RespM) (x : RespM) :
    Persistent (respRev (GF := GF) γ pre x) := by
  unfold respRev; infer_instance

/-- An event-less response's revision is the last of a log the store had notified, or (a
compaction response) `0`. -/
def revLbOf (γ : WsNames) (y : RespM) : IProp GF :=
  iprop(⌜y.evs ≠ []⌝ ∨ (∃ L : Log, notifiedLb γ L ∗ ⌜sint.Z y.rev + 1 = (L.length : Int)⌝) ∨
    ⌜y.compactRev ≠ W64 0 ∧ y.rev = W64 0⌝)

instance revLbOf_persistent (γ : WsNames) (y : RespM) : Persistent (revLbOf (GF := GF) γ y) := by
  unfold revLbOf; infer_instance

theorem revLbOf_of (γ : WsNames) (pre : List RespM) (y : RespM) :
    respRev (GF := GF) γ pre y ⊢ revLbOf γ y := by
  unfold respRev revLbOf
  iintro ⟨(%h | ⟨%L, #Hl, %h⟩ | %h), -⟩
  · ileft; ipureintro; exact h
  · iright; ileft; iexists L; iframe Hl; ipureintro; exact h.1
  · iright; iright; ipureintro; exact h

/-- **A watch response's compaction revision is permitted** (C3's store law). -/
theorem respRev_cmpPerm (γ : WsNames) (pre : List RespM) (y : RespM) :
    respRev (GF := GF) γ pre y ⊢ cmpPermOf γ y := by
  unfold respRev
  iintro ⟨-, #H, -⟩
  iexact H

/-- **Below the notified log** (K2e-5): with a fraction of its authority at `Lx`, every event-less
response whose revision is the last of a notified log is at most `Lx`'s last. -/
theorem revLbs_le (γ : WsNames) (q : Qp) (Lx : Log) (hLx : Lx ≠ []) :
    ∀ l : List RespM, monoListAuthOwn (GF := GF) γ.wlog q Lx ∗ □ ([∗list] y ∈ l, revLbOf γ y) ⊢
      ⌜∀ y ∈ l, y.evs = [] → sint.Z y.rev + 1 ≤ (Lx.length : Int)⌝
  | [] => by iintro -; ipureintro; intro y hy; cases hy
  | y :: l => by
    iintro ⟨Ha, #H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Hy, #Hl⟩
    icases persistent_entails_right (revLbs_le γ q Lx hLx l) $$ [$Ha $Hl] with ⟨%ih, ⟨Ha, -⟩⟩
    iunfold revLbOf at Hy
    icases Hy with (%hne | ⟨%Ly, #Hlb, %hy⟩ | %hc)
    · ipureintro
      intro y' hy' he
      rcases List.mem_cons.1 hy' with rfl | h
      · exact absurd he hne
      · exact ih y' h he
    · iunfold notifiedLb at Hlb
      ihave %hp := mono_list_auth_lb_valid _ _ _ _ $$ Ha Hlb
      ipureintro
      intro y' hy' he
      rcases List.mem_cons.1 hy' with rfl | h
      · have := hp.2.length_le; omega
      · exact ih y' h he
    · -- a compaction response: revision `0`, below a non-empty log's length
      ipureintro
      intro y' hy' he
      rcases List.mem_cons.1 hy' with rfl | h
      · rw [hc.2]
        have : 0 < Lx.length := List.length_pos_iff.2 hLx
        have : sint.Z (W64 0) = 0 := rfl
        omega
      · exact ih y' h he

/-- **What a response sent covers** (K1b): the watchers it covers (`covFact`), its completeness
for an id `-1` (`respCompl`), that an event-less one covers its watcher, and its revision
(`respRev`). A compaction response (watches across a compaction, 2026-11-01: `chooseAll`'s, no
events, revision `0`) covers nothing: it is exempt from covering its watcher, and its
`respRev` is the compaction arm. -/
def respCov (γ : WsNames) (γc : WatchChanNames) (pre : List RespM) (x : RespM) : IProp GF :=
  iprop((□ ∀ w' : Loc, ⌜w' ∈ x.cov⌝ -∗ covFact γ γc pre w' x.rev) ∗ respCompl γc x ∗
    ⌜x.evs = [] → x.compactRev = W64 0 → x.w ∈ x.cov⌝ ∗ respRev γ pre x)

theorem respCov_rev (γ : WsNames) (γc : WatchChanNames) (pre : List RespM) (x : RespM) :
    respCov (GF := GF) γ γc pre x ⊢ revLbOf γ x := by
  unfold respCov
  iintro ⟨-, -, -, #Hr⟩
  iapply revLbOf_of γ pre x $$ Hr

/-- **A covered response's compaction revision is permitted** (C3's watch side, 2026-11-02). -/
theorem respCov_cmpPerm (γ : WsNames) (γc : WatchChanNames) (pre : List RespM) (x : RespM) :
    respCov (GF := GF) γ γc pre x ⊢ cmpPermOf γ x := by
  unfold respCov
  iintro ⟨-, -, -, #Hr⟩
  iapply respRev_cmpPerm γ pre x $$ Hr

instance respCov_persistent (γ : WsNames) (γc : WatchChanNames) (pre : List RespM) (x : RespM) :
    Persistent (respCov (GF := GF) γ γc pre x) := by
  unfold respCov; infer_instance

/-- **The channel's sent list and registration indices** (unit W-K): the sent list's authority
(`sentl`), the registration indices' (`regi`: the registered watchers `L`'s, each at most the
sent list's length; a response of id `-1` sent at or after a watcher's registration lists it
in its `regs`), and what each response sent covers (`respCov`, K1b). -/
def regsOk (RI : GMap Loc Nat) (sent : List RespM) : Prop :=
  ∀ w n k x, RI !! w = some n → n ≤ k → sent[k]? = some x → x.id = W64 (-1) → w ∈ x.regs

/-- Each response sent is at its own position (K1b). -/
def idxOk (sent : List RespM) : Prop := ∀ (k : Nat) (x : RespM), sent[k]? = some x → x.idx = k

def sentAuth (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc) : IProp GF :=
  iprop(monoListAuthOwn γc.sentl 1 sent ∗ ∃ RI : GMap Loc Nat, ghostMapAuth γc.regi 1 RI ∗
    ⌜(∀ w, (RI !! w).isSome → w ∈ L) ∧ (∀ w n, RI !! w = some n → n ≤ sent.length) ∧
      regsOk RI sent ∧ idxOk sent⌝ ∗
    □ ([∗list] k ↦ x ∈ sent, respCov γ γc (sent.take k) x))

/-- **The events the client received for an id are those sent for its watcher** (pure): when every
response of the id is the watcher's, and every response of the watcher carries the id or no event
(a `-1` progress response), `recvEvs` by id is the watcher's sent events. (The channel invariant
gives the premises: `respOk` and `chanRegFact`, an id the stream assigned names one watcher.) -/
theorem recvEvs_toW (sent : List RespM) (id : w64) (w : Loc)
    (h1 : ∀ x ∈ sent, x.id = id → x.w = w) (h2 : ∀ x ∈ sent, x.w = w → x.id = id ∨ x.evs = []) :
    api.recvEvs (sent.map RespM.toW) id =
      ((sent.filter (fun x => decide (x.w = w))).map RespM.evs).flatten := by
  induction sent with
  | nil => rfl
  | cons x sent ih =>
    have ih' := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
    unfold api.recvEvs at ih' ⊢
    simp only [List.map_cons, List.filter_cons]
    by_cases hi : x.id = id
    · have hw : x.w = w := h1 x (List.mem_cons_self ..) hi
      simp [RespM.toW, hi, hw, ih']
    · by_cases hw : x.w = w
      · have he : x.evs = [] := (h2 x (List.mem_cons_self ..) hw).resolve_left hi
        simp [RespM.toW, hi, hw, he, ih']
      · simp [RespM.toW, hi, hw, ih']

/-- **The stream's API names** (`api.WsAbs`) of the channel `ch` (names `γc`) of a stream of the
watchable store `γ`. -/
abbrev wsAbsOf (γ : WsNames) (ch : Loc) (γc : WatchChanNames) : api.WsAbs :=
  ⟨γ.st.api, γc.aev, γc.ans, γc.arcv, γc.arx, ch, γc.ch, γc.recv, γc.acl⟩

/-- **Every registration of the stream's history is a watcher registered on the channel**
(persistent; 2026-11-05, the sends' premises): for each `.reg id rg _ _` of the history `l`, a
watcher of the channel's registered set (`γc.reg`) with the fixed range `rg`, whose id is `id`.
What a `-1` response's sender needs for `stampsAt`: every watcher of the stream's state is one of
the channel's, so covered by the response or cancelled (`respCompl`). Only a registration adds to
it (`regWit_app`). -/
def regWit (γc : WatchChanNames) (l : List api.sent.SEv) : IProp GF :=
  iprop(□ ∀ (id : w64) (rg : WatchRange) (fg : GName) (lo : Nat),
    ⌜api.sent.SEv.reg id rg fg lo ∈ l⌝ -∗
    ∃ (w : Loc) (fcs : GoSlice), ghostMapElem γc.reg w DFrac.discard () ∗ watcherFixed w rg fcs ∗
      ⌜id = rg.id⌝)

instance regWit_persistent (γc : WatchChanNames) (l : List api.sent.SEv) :
    Persistent (regWit (GF := GF) γc l) := by
  unfold regWit; infer_instance

theorem regWit_nil (γc : WatchChanNames) : ⊢ regWit (GF := GF) γc [] := by
  unfold regWit
  iintro !> %id %rg %fg %lo %h
  simp at h

/-- An event other than a registration appended: the witnesses stay. -/
theorem regWit_app (γc : WatchChanNames) (l : List api.sent.SEv) (e : api.sent.SEv)
    (he : ∀ id rg fg lo, e ≠ .reg id rg fg lo) : regWit (GF := GF) γc l ⊢ regWit γc (l ++ [e]) := by
  unfold regWit
  iintro #H
  iintro !> %id %rg %fg %lo %h
  rcases List.mem_append.1 h with h | h
  · iapply H $$ %id %rg %fg %lo %h
  · rw [List.mem_singleton] at h; exact absurd h.symm (he id rg fg lo)

/-- A registration appended, with its watcher's witness. -/
theorem regWit_reg (γc : WatchChanNames) (l : List api.sent.SEv) (w : Loc) (rg : WatchRange)
    (fcs : GoSlice) (fg : GName) (lo : Nat) :
    regWit (GF := GF) γc l ∗ ghostMapElem γc.reg w DFrac.discard () ∗ watcherFixed w rg fcs ⊢
      regWit γc (l ++ [.reg rg.id rg fg lo]) := by
  unfold regWit
  iintro ⟨#H, #Hr, #Hf⟩
  iintro !> %id %rg' %fg' %lo' %h
  rcases List.mem_append.1 h with h | h
  · iapply H $$ %id %rg' %fg' %lo' %h
  · rw [List.mem_singleton] at h
    cases h
    iexists w, fcs
    iframe Hr Hf
    ipureintro; rfl

/-- **The channel invariant's API part** (stage 2 of the mvcc API, the watch chain, 2026-11-05):
the stream's history (`api.chanApiAt`, `Api/StreamSteps.lean`), its sends the responses sent on
the channel (`sent`, as the client sees them), the consumer's view (the invariant's half of
`γc.arcv`) the channel's received prefix (`recv`, as the client sees it); every registration of
the history a watcher registered on the channel (`regWit`, for the `-1` sends' `stampsAt`). -/
def chanApi (γ : WsNames) (ch : Loc) (γc : WatchChanNames) (sent recv : List RespM) : IProp GF :=
  iprop(∃ (l : List api.sent.SEv) (dec : GName → List (EvM → Bool)),
    api.chanApiAt (wsAbsOf γ ch γc) l dec (recv.map RespM.toW) ∗
    ⌜api.sent.sendsOf l = sent.map RespM.toW⌝ ∗ regWit γc l)

/-- **What a receiver knows of the stream's history** (persistent): a well-formed lower bound of
it, with a lower bound of the client's count at it, whose sends extend the responses received
(as the client sees them): what `wsRecv` keeps. -/
def apiRecvLb (γ : WsNames) (ch : Loc) (γc : WatchChanNames) (rs : List RespM) : IProp GF :=
  iprop(∃ (l : List api.sent.SEv) (dec : GName → List (EvM → Bool)),
    api.logTok (wsAbsOf γ ch γc) l dec ∗ monoNatLbOwn (wsAbsOf γ ch γc).ns (api.sent.nsCount l) ∗
    ⌜rs.map RespM.toW <+: api.sent.sendsOf l⌝)

instance apiRecvLb_persistent (γ : WsNames) (ch : Loc) (γc : WatchChanNames) (rs : List RespM) :
    Persistent (apiRecvLb (GF := GF) γ ch γc rs) := by
  unfold apiRecvLb; infer_instance

/-- **A receive's API step**: the next response sent received, the consumer's view (its half of
`γc.arcv`) and the invariant's moved together, the receiver's lower bound minted. -/
theorem chanApi_recv (γ : WsNames) (ch : Loc) (γc : WatchChanNames) (sent recv : List RespM)
    (r : RespM) (hp : recv ++ [r] <+: sent) :
    chanApi (GF := GF) γ ch γc sent recv ∗ ghostVar γc.arcv (1 : Qp).half (recv.map RespM.toW) ==∗
      chanApi γ ch γc sent (recv ++ [r]) ∗
      ghostVar γc.arcv (1 : Qp).half ((recv ++ [r]).map RespM.toW) ∗ apiRecvLb γ ch γc (recv ++ [r]) := by
  unfold chanApi api.chanApiAt apiRecvLb
  rw [show (wsAbsOf γ ch γc).rcv = γc.arcv from rfl]
  iintro ⟨⟨%l, %dec, ⟨Ha, %hw, #Hf, #He, Hr, #Hn⟩, %hs, #Hwit⟩, Hc⟩
  have hp' : (recv ++ [r]).map RespM.toW <+: api.sent.sendsOf l := by
    rw [hs]; exact hp.map _
  imod ghostVar_update_2 ((recv ++ [r]).map RespM.toW) γc.arcv _ (1 : Qp).half _ (1 : Qp).half
    (Qp.half_add_half 1) $$ Hr Hc with ⟨Hr, Hc⟩
  ihave #Hlb := monoListLbOwn_get _ 1 l $$ Ha
  imodintro
  isplitl [Ha Hr]
  · iexists l, dec
    iframe Ha Hr Hf He Hn Hwit
    ipureintro; exact ⟨⟨hw.1, hp'⟩, hs⟩
  isplitl [Hc]
  · iexact Hc
  iexists l, dec
  iframe Hn
  isplitr
  · unfold api.logTok; iframe Hlb Hf He; ipureintro; exact hw.1
  ipureintro; exact hp'

/-- **The channel's sends bound a lower bound's** (the non-blocking receive's empty case): a
`wsSentLb` of the stream is at most the responses sent. -/
theorem chanApi_sentLb (γ : WsNames) (ch : Loc) (γc : WatchChanNames) (sent recv : List RespM)
    (n : Nat) :
    chanApi (GF := GF) γ ch γc sent recv ∗ api.wsSentLbI (wsAbsOf γ ch γc) n ⊢
      chanApi γ ch γc sent recv ∗ ⌜n ≤ sent.length⌝ := by
  unfold chanApi
  iintro ⟨⟨%l, %dec, Ha, %hs, #Hwit⟩, #Hlb⟩
  icases api.chanApiAt_sentLb _ l dec _ n $$ [$Ha $Hlb] with ⟨Ha, %hn⟩
  rw [hs, List.length_map] at hn
  isplitl
  · iexists l, dec; iframe Ha Hwit; ipureintro; exact hs
  ipureintro; exact hn

/-- **The stream channel `ch`'s invariant** (see the module docstring); unit W-M2: every
registered watcher's `chanRegFact`, and every response of id `-1` sent carries the channel's
progress fact; stage 2 of the mvcc API: its API part (`chanApi`), and every registered watcher's
registration in the stream's history (`chanRegW`, for the sends' `factAgree`). -/
def watchChanInv (γ : WsNames) (ch : Loc) (γc : WatchChanNames) : IProp GF :=
  iprop(∃ (s : ChanState WatchResponse) (sent recv : List RespM) (vs : List WatchResponse)
      (L : List Loc),
    "Hch" ∷ ownChan γc.ch WatchResponse s ∗
    "Hrecv" ∷ ghostVar γc.recv (1 : Qp).half recv ∗
    "%Hpre" ∷ ⌜recv <+: sent⌝ ∗
    "%Hinfl" ∷ ⌜chanInflight s = some vs⌝ ∗
    "#Hvs" ∷ respsIs vs (sent.drop recv.length) ∗
    "Hpk" ∷ respsPk vs (sent.drop recv.length) ∗
    "#Hok" ∷ □ ([∗list] r ∈ sent, respOk r) ∗
    "Hregl" ∷ ghostVar γc.regl (1 : Qp).half L ∗
    "Hcl" ∷ (if chanIsClosed s then ghostVar γc.regl (1 : Qp).half L else iprop(True)) ∗
    "Hreg" ∷ ghostMapAuth γc.reg 1 (regMap L) ∗
    "%Hnd" ∷ ⌜L.Nodup ∧ ∀ x ∈ sent, x.w ∈ L⌝ ∗
    "#Hrf" ∷ □ ([∗list] w ∈ L, chanRegFact γc w) ∗
    "#Hrt" ∷ □ ([∗list] w ∈ L, chanRegW γ γc w) ∗
    "#Hpf" ∷ □ ([∗list] r ∈ sent, ⌜r.id = W64 (-1)⌝ → progFact γc.prog) ∗
    "Hsentl" ∷ sentAuth γ γc sent L ∗
    "Hws" ∷ ([∗list] w ∈ L, chanWatcher γ γc (chanIsClosed s) sent w) ∗
    "Hapi" ∷ chanApi γ ch γc sent recv)

/-- **What the client received for a watcher's id is what was sent for the watcher** (from the
channel invariant's persistent facts: every response's `respOk`, every registered watcher's
`chanRegFact`): the premises of `recvEvs_toW` at a registered watcher's own id. -/
theorem chan_recvEvs (γc : WatchChanNames) (sent : List RespM) (L : List Loc) (w : Loc)
    (r : WatchRange) (fcs : GoSlice) (hL : ∀ x ∈ sent, x.w ∈ L) (hw : w ∈ L)
    (hid : r.id ≠ W64 (-1)) :
    □ ([∗list] x ∈ sent, respOk (GF := GF) x) ∗ □ ([∗list] w' ∈ L, chanRegFact γc w') ∗
      watcherFixed w r fcs ⊢
      ⌜api.recvEvs (sent.map RespM.toW) r.id =
        ((sent.filter (fun x => decide (x.w = w))).map RespM.evs).flatten⌝ := by
  iintro ⟨#Hok, #Hrf, #Hfix⟩
  icases BigSepL.bigSepL_mem_acc hw $$ Hrf with ⟨Hrw, -⟩
  iunfold chanRegFact at Hrw
  icases Hrw with ⟨%rw, %fw, #Hfw, #Hidw, -⟩
  ihave %Hagw := watcherFixed_agree w r rw fcs fw $$ [$Hfix $Hfw]
  obtain ⟨rfl, -⟩ := Hagw
  ihave %h1 : ⌜∀ x ∈ sent, x.id = r.id → x.w = w⌝ $$ []
  · iapply pure_forall.2; iintro %x
    iapply pure_forall.2; iintro %hx
    iapply pure_forall.2; iintro %hi
    icases BigSepL.bigSepL_mem_acc hx $$ Hok with ⟨Hx, -⟩
    iunfold respOk at Hx
    icases Hx with ⟨-, %rr, %fr, #Hfr, %hrr⟩
    icases BigSepL.bigSepL_mem_acc (hL x hx) $$ Hrf with ⟨Hrx, -⟩
    iunfold chanRegFact at Hrx
    icases Hrx with ⟨%rx, %fx, #Hfx, #Hidx, -⟩
    ihave %Hagx := watcherFixed_agree x.w rr rx fr fx $$ [$Hfr $Hfx]
    obtain ⟨rfl, -⟩ := Hagx
    have hxid : rr.id = r.id := by
      rcases hrr.2.1 with h | h
      · rw [← h, hi]
      · exact absurd (hi ▸ h) hid
    rw [hxid]
    iunfold chanIdAssigned at Hidx Hidw
    iapply ghostMapElem_agree $$ Hidx Hidw
  ihave %h2 : ⌜∀ x ∈ sent, x.w = w → x.id = r.id ∨ x.evs = []⌝ $$ []
  · iapply pure_forall.2; iintro %x
    iapply pure_forall.2; iintro %hx
    iapply pure_forall.2; iintro %hxw
    icases BigSepL.bigSepL_mem_acc hx $$ Hok with ⟨Hx, -⟩
    iunfold respOk at Hx
    icases Hx with ⟨-, %rr, %fr, #Hfr, %hrr⟩
    rw [hxw]
    ihave %Hagx := watcherFixed_agree w rr r fr fcs $$ [$Hfr $Hfix]
    ipureintro
    obtain ⟨rfl, -⟩ := Hagx
    by_cases he : x.evs = []
    · exact Or.inr he
    · exact Or.inl (hrr.1 he)
  ipureintro
  exact recvEvs_toW sent r.id w h1 h2

/-- **The channel had sent `l` (at least)** (persistent; unit W-K): a snapshot of the channel's
sent list (`sentl`). -/
def chanSentLb (γc : WatchChanNames) (l : List RespM) : IProp GF := monoListLbOwn γc.sentl l

instance chanSentLb_persistent (γc : WatchChanNames) (l : List RespM) :
    Persistent (chanSentLb (GF := GF) γc l) := by
  unfold chanSentLb; infer_instance

/-- **The stream's channel had sent `l` (at least)** (persistent; unit W-K): `chanSentLb`, named
through the stream's names (`γo.sentl = γc.sentl`, `isWatchStream`). -/
def streamSentLb (γo : WsStreamNames) (l : List RespM) : IProp GF := monoListLbOwn γo.sentl l

instance streamSentLb_persistent (γo : WsStreamNames) (l : List RespM) :
    Persistent (streamSentLb (GF := GF) γo l) := by
  unfold streamSentLb; infer_instance

/-- **`w` was registered on the channel when its sent list had length `n`** (persistent; K1b). -/
def chanRegAt (γc : WatchChanNames) (w : Loc) (n : Nat) : IProp GF :=
  ghostMapElem γc.regi w DFrac.discard n

instance chanRegAt_persistent (γc : WatchChanNames) (w : Loc) (n : Nat) :
    Persistent (chanRegAt (GF := GF) γc w n) := by
  unfold chanRegAt; infer_instance

open Iris.ProofMode in
theorem sentAuth_lb (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc) :
    sentAuth (GF := GF) γ γc sent L ⊢ sentAuth γ γc sent L ∗ chanSentLb γc sent := by
  unfold sentAuth chanSentLb
  iintro ⟨Ha, Hr⟩
  ihave #Hlb := monoListLbOwn_get γc.sentl 1 sent $$ Ha
  iframe Ha Hr Hlb

open Iris.ProofMode in
theorem sentAuth_lb_valid (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (l : List RespM) :
    sentAuth (GF := GF) γ γc sent L ∗ chanSentLb γc l ⊢ sentAuth γ γc sent L ∗ ⌜l <+: sent⌝ := by
  unfold sentAuth chanSentLb
  iintro ⟨⟨Ha, Hr⟩, #Hl⟩
  ihave %H := mono_list_auth_lb_valid _ _ _ _ $$ Ha Hl
  iframe Ha Hr
  ipureintro; exact H.2

open Iris.ProofMode in
theorem sentAuth_snoc (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (x : RespM) (hx : x.id = W64 (-1) → ∀ w ∈ L, w ∈ x.regs) (hxi : x.idx = sent.length) :
    ⊢ sentAuth (GF := GF) γ γc sent L -∗ respCov γ γc sent x ==∗ sentAuth γ γc (sent ++ [x]) L := by
  unfold sentAuth
  iintro ⟨Ha, %RI, Hr, %HRI, #Hc⟩ #Hx
  imod monoListAuthOwn_update_app [x] $$ Ha with ⟨Ha, -⟩
  imodintro
  iframe Ha
  iexists RI
  iframe Hr
  isplitr
  · ipureintro
    refine ⟨HRI.1, fun w n h => ?_, fun w n k y h hk hy hid => ?_, fun k y => ?_⟩
    · have := HRI.2.1 w n h
      simp only [List.length_append, List.length_singleton]; omega
    · by_cases hks : k < sent.length
      · rw [List.getElem?_append_left hks] at hy
        exact HRI.2.2.1 w n k y h hk hy hid
      · have hk' : k = sent.length := by
          have := (List.getElem?_eq_some_iff.1 hy).1
          simp only [List.length_append, List.length_singleton] at this; omega
        subst hk'
        rw [List.getElem?_append_right (Nat.le_refl _)] at hy
        simp at hy; subst hy
        exact hx hid w (HRI.1 w (by rw [h]; rfl))
    · show (sent ++ [x])[k]? = some y → y.idx = k
      intro hy
      by_cases hks : k < sent.length
      · rw [List.getElem?_append_left hks] at hy
        exact HRI.2.2.2 k y hy
      · have hk' : k = sent.length := by
          have := (List.getElem?_eq_some_iff.1 hy).1
          simp only [List.length_append, List.length_singleton] at this; omega
        subst hk'
        rw [List.getElem?_append_right (Nat.le_refl _)] at hy
        simp at hy; subst hy
        exact hxi
  imodintro
  iapply BigSepL.bigSepL_snoc.2
  isplitl
  · iapply (BigSepL.bigSepL_mono (fun {k y} hk => by
      have hk' : k < sent.length := (List.getElem?_eq_some_iff.1 hk).1
      rw [List.take_append_of_le_length (by omega)])) $$ Hc
  rw [List.take_left]; iexact Hx

open Iris.ProofMode in
theorem sentAuth_register (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (w : Loc) (hw : w ∉ L) :
    ⊢ sentAuth (GF := GF) γ γc sent L ==∗ sentAuth γ γc sent (w :: L) ∗ chanRegAt γc w sent.length := by
  unfold sentAuth chanRegAt
  iintro ⟨Ha, %RI, Hr, %HRI, #Hc⟩
  have hn : RI.lookup w = none := by
    cases h : RI.lookup w with
    | none => rfl
    | some _ => exact absurd (HRI.1 w (by rw [show RI !! w = RI.lookup w from rfl, h]; rfl)) hw
  imod ghost_map_insert_persist w sent.length hn $$ Hr with ⟨Hr, #He⟩
  imodintro
  iframe Ha He
  iexists RI.insert w sent.length
  iframe Hr Hc
  ipureintro
  refine ⟨fun x hx => ?_, fun x n h => ?_, fun x n k y h hk hy hid => ?_, HRI.2.2.2⟩
  · by_cases e : w = x
    · subst e; exact List.mem_cons_self
    · rw [show (RI.insert w sent.length) !! x = (<[w := sent.length]> RI) !! x from rfl,
        GMap.lookup_insert_ne _ _ e] at hx
      exact List.mem_cons_of_mem _ (HRI.1 x hx)
  · by_cases e : w = x
    · subst e
      rw [show (RI.insert w sent.length) !! w = (<[w := sent.length]> RI) !! w from rfl,
        GMap.lookup_insert] at h
      cases h; exact Nat.le_refl _
    · rw [show (RI.insert w sent.length) !! x = (<[w := sent.length]> RI) !! x from rfl,
        GMap.lookup_insert_ne _ _ e] at h
      exact HRI.2.1 x n h
  · by_cases e : w = x
    · subst e
      rw [show (RI.insert w sent.length) !! w = (<[w := sent.length]> RI) !! w from rfl,
        GMap.lookup_insert] at h
      cases h
      have := (List.getElem?_eq_some_iff.1 hy).1; omega
    · rw [show (RI.insert w sent.length) !! x = (<[w := sent.length]> RI) !! x from rfl,
        GMap.lookup_insert_ne _ _ e] at h
      exact HRI.2.2.1 x n k y h hk hy hid

open Iris.ProofMode in
theorem sentAuth_reg_le (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (w : Loc) (n : Nat) : sentAuth (GF := GF) γ γc sent L ∗ chanRegAt γc w n ⊢ ⌜n ≤ sent.length⌝ := by
  unfold sentAuth chanRegAt
  iintro ⟨⟨-, %RI, Hr, %HRI, -⟩, He⟩
  ihave %Hl := ghost_map_lookup $$ Hr He
  ipureintro; exact HRI.2.1 w n Hl

open Iris.ProofMode in
/-- **A response of id `-1` sent after a watcher's registration lists it** (K1b). -/
theorem sentAuth_reg_regs (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (w : Loc) (n : Nat) : sentAuth (GF := GF) γ γc sent L ∗ chanRegAt γc w n ⊢
      ⌜∀ k x, n ≤ k → sent[k]? = some x → x.id = W64 (-1) → w ∈ x.regs⌝ := by
  unfold sentAuth chanRegAt
  iintro ⟨⟨-, %RI, Hr, %HRI, -⟩, He⟩
  ihave %Hl := ghost_map_lookup $$ Hr He
  ipureintro; exact fun k x hk hx hid => HRI.2.2.1 w n k x Hl hk hx hid

open Iris.ProofMode in
/-- `sentAuth_reg_regs` for a list of registered watchers (K2e-7d). -/
theorem sentAuth_reg_regsL (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc) :
    ∀ ps : List (Loc × Nat), sentAuth (GF := GF) γ γc sent L ∗
      □ ([∗list] p ∈ ps, chanRegAt γc p.1 p.2) ⊢
      ⌜∀ p ∈ ps, ∀ k x, p.2 ≤ k → sent[k]? = some x → x.id = W64 (-1) → p.1 ∈ x.regs⌝
  | [] => by iintro -; ipureintro; intro p hp; cases hp
  | p :: ps => by
    iintro ⟨Hs, #Hl⟩
    ihave ⟨#Hp, #Hl'⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    icases (persistent_entails_right (sentAuth_reg_regs (GF := GF) γ γc sent L p.1 p.2))
      $$ [$Hs $Hp] with ⟨%H1, ⟨Hs, -⟩⟩
    ihave %H2 := sentAuth_reg_regsL γ γc sent L ps $$ [$Hs $Hl']
    ipureintro
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact H1
    · exact H2 q hq

open Iris.ProofMode in
/-- **Each response sent is at its own position** (K1b). -/
theorem sentAuth_idx (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc) :
    sentAuth (GF := GF) γ γc sent L ⊢ ⌜idxOk sent⌝ := by
  unfold sentAuth
  iintro ⟨-, %RI, -, %HRI, -⟩
  ipureintro; exact HRI.2.2.2

/-- **What a sender of a response of id `-1` says of the channel** (persistent; K1b;
`watcher.send`): from its resource `CS` (lent), the channel's record of the registered watchers
(`regl`, at `L`) and the target watcher `γw` live, the progress fact, and every watcher of `L`
covered (`covl`) or cancelled for its reason. -/
def complW (γw : WatcherNames) (ql : Qp) (CS : IProp GF) (covl : List Loc) (id rev : w64)
    (evm : List EvM) : IProp GF :=
  iprop(□ ∀ L : List Loc, ⌜id = W64 (-1)⌝ -∗ CS -∗ ghostVar γw.wc.regl (1 : Qp).half L -∗
    dghostVar γw.live (DFrac.own ql) true -∗
    CS ∗ ghostVar γw.wc.regl (1 : Qp).half L ∗ dghostVar γw.live (DFrac.own ql) true ∗
      progFact γw.wc.prog ∗ □ (∀ w : Loc, ⌜w ∈ L⌝ -∗ ⌜w ∈ covl⌝ ∨ rsnW γw.wc w) ∗
      ⌜1 ≤ sint.Z rev ∧ evm = []⌝)

instance complW_persistent (γw : WatcherNames) (ql : Qp) (CS : IProp GF) (covl : List Loc)
    (id rev : w64) (evm : List EvM) : Persistent (complW γw ql CS covl id rev evm) := by
  unfold complW; infer_instance

open Iris.ProofMode in
/-- What a send learns of a response's id (K1b): `w`'s own (not `-1`), or with `complW`: for id
`-1`, the progress fact and every registered watcher (`L`) covered or cancelled for its
reason. -/
theorem complW_facts (γw : WatcherNames) (ql : Qp) (CS : IProp GF) (L covl : List Loc)
    (id rid rev : w64) (evm : List EvM) (hrid : rid ≠ W64 (-1)) :
    CS ∗ (⌜id = rid⌝ ∨ ⌜id = W64 (-1)⌝ ∗ complW γw ql CS covl id rev evm) ∗
      ghostVar γw.wc.regl (1 : Qp).half L ∗ dghostVar γw.live (DFrac.own ql) true ⊢
    CS ∗ ghostVar γw.wc.regl (1 : Qp).half L ∗ dghostVar γw.live (DFrac.own ql) true ∗
      (⌜id = W64 (-1)⌝ → progFact γw.wc.prog) ∗
      (⌜id ≠ W64 (-1)⌝ ∨ ((□ ∀ w : Loc, ⌜w ∈ L⌝ -∗ ⌜w ∈ covl⌝ ∨ rsnW γw.wc w) ∗
        ⌜1 ≤ sint.Z rev ∧ evm = []⌝)) := by
  iintro ⟨HCS, #Hid, Hregl, Hlv⟩
  by_cases hm : id = W64 (-1)
  · icases Hid with (%Heq | ⟨-, #Hw⟩)
    · exact absurd (Heq ▸ hm) hrid
    iunfold complW at Hw
    icases Hw $$ %L %hm HCS Hregl Hlv with ⟨HCS, Hregl, Hlv, #Hp, #Hcm, %Hr1⟩
    iframe HCS Hregl Hlv
    isplitr
    · iintro %_; iexact Hp
    iright; iframe Hcm; ipureintro; exact Hr1
  · iframe HCS Hregl Hlv
    isplitr
    · iintro %h; exact absurd h hm
    ileft; ipureintro; exact hm

/-- **What `progressIfSync`'s caller says for a response of id `-1`** (persistent; K1b): from its
resource `CS` (lent), the channel's record of the registered watchers (`regl`, at `L`) and a
watcher `u` of the map `M` live, every watcher of `L` is one of `M` or cancelled for its
reason. -/
def complWS (γ : WsNames) (γc : WatchChanNames) (M : GMap w64 Loc) (CS : IProp GF) : IProp GF :=
  iprop(□ ∀ (L : List Loc) (u : Loc) (γw : WatcherNames) (ql : Qp),
    ⌜∃ id : w64, M !! id = some u⌝ -∗ watcherMeta γ u γw -∗ CS -∗
    ghostVar γc.regl (1 : Qp).half L -∗ dghostVar γw.live (DFrac.own ql) true -∗
    CS ∗ ghostVar γc.regl (1 : Qp).half L ∗ dghostVar γw.live (DFrac.own ql) true ∗
      □ (∀ w : Loc, ⌜w ∈ L⌝ -∗ (∃ id : w64, ⌜M !! id = some w⌝) ∨ rsnW γc w))

instance complWS_persistent (γ : WsNames) (γc : WatchChanNames) (M : GMap w64 Loc)
    (CS : IProp GF) : Persistent (complWS γ γc M CS) := by
  unfold complWS; infer_instance

/-- **What a sender says of a watcher a progress response covers** (persistent; K1b;
`watcher.send`'s `covPre`): the watcher `c.w` of names `c.γw` on the channel, its fixed fields, a
lower bound of its delivered events (`c.evsw`), those the range's of `[lo, c.d)` (`evsWf`), `c.d`
past the response's revision, and it registered on the channel. -/
structure CovArg where
  w : Loc
  γw : WatcherNames
  r : WatchRange
  fcs : GoSlice
  evsw : List EvM
  d : Nat

def covEntry (γ : WsNames) (γc : WatchChanNames) (rev : w64) (c : CovArg) : IProp GF :=
  iprop(watcherMeta γ c.w c.γw ∗ ⌜c.γw.wc = γc⌝ ∗ watcherFixed c.w c.r c.fcs ∗
    monoListLbOwn c.γw.evs c.evsw ∗ evsWf γ c.r c.γw.lo c.evsw c.d ∗
    ⌜sint.Z rev + 1 ≤ (c.d : Int) ∧ ((c.d : Int) ≤ sint.Z rev + 1 ∨ c.d ≤ c.γw.lo) ∧
      (c.γw.lo : Int) ≤ sint.Z rev + 1⌝ ∗
    ghostMapElem γc.reg c.w DFrac.discard ())

instance covEntry_persistent (γ : WsNames) (γc : WatchChanNames) (rev : w64) (c : CovArg) :
    Persistent (covEntry (GF := GF) γ γc rev c) := by
  unfold covEntry; infer_instance

def covPre (γ : WsNames) (γc : WatchChanNames) (rev : w64) (cs : List CovArg) : IProp GF :=
  [∗list] c ∈ cs, covEntry γ γc rev c

/-- **The covered watchers' delivered events, lent** (K2e-4): a fraction `q` of each one's
delivered events' authority, at the sender's `c.evsw`. While the sender holds it, the channel's
record of the watcher's events is the sender's (`cov_one`). -/
def covAuth (q : Qp) (cs : List CovArg) : IProp GF :=
  [∗list] c ∈ cs, monoListAuthOwn c.γw.evs q c.evsw

theorem covAuth_nil (q : Qp) : ⊢ covAuth (GF := GF) q [] := by
  unfold covAuth; iapply BigSepL.bigSepL_nil.2; iempintro

theorem covPre_nil (γ : WsNames) (γc : WatchChanNames) (rev : w64) :
    ⊢ covPre (GF := GF) γ γc rev [] := by
  unfold covPre; iapply BigSepL.bigSepL_nil.2; iempintro

instance covPre_persistent (γ : WsNames) (γc : WatchChanNames) (rev : w64) (cs : List CovArg) :
    Persistent (covPre (GF := GF) γ γc rev cs) := by
  unfold covPre; infer_instance

open Iris.ProofMode in
/-- **One covered watcher** (K1b): from the sender's `covEntry` and the channel's entry for the
watcher, its coverage of the responses `sent` so far. -/
theorem cov_one (γ : WsNames) (γc : WatchChanNames) (closed : Bool) (sent : List RespM)
    (L : List Loc) (rev : w64) (q : Qp) (c : CovArg) :
    covEntry (GF := GF) γ γc rev c ∗ monoListAuthOwn c.γw.evs q c.evsw ∗
      ghostMapAuth γc.reg 1 (regMap L) ∗
      ([∗list] w ∈ L, chanWatcher γ γc closed sent w) ⊢
    monoListAuthOwn c.γw.evs q c.evsw ∗ ghostMapAuth γc.reg 1 (regMap L) ∗
      ([∗list] w ∈ L, chanWatcher γ γc closed sent w) ∗ covFact γ γc sent c.w rev := by
  iintro ⟨Hce, Hq, Hreg, Hws⟩
  iunfold covEntry at Hce
  icases Hce with ⟨#Hm, %Hwc, #Hf, #Hlb, #Hwf, %Hrev, #Hreg1⟩
  ihave %Hl := ghost_map_lookup $$ Hreg Hreg1
  have hmem : c.w ∈ L := (regMap_lookup L c.w).1 (by
    rw [show (regMap L !! c.w) = (regMap L).lookup c.w from rfl, Hl]; rfl)
  icases BigSepL.bigSepL_mem_acc hmem $$ Hws with ⟨Hcw, Hback⟩
  iunfold chanWatcher at Hcw
  icases Hcw with ⟨%γw', %r', %fcs', %evsw', %D, %d', #Hm', %Hwc', %Hslo, #Hf', Ha', %HD, #HDf,
    #Hwf', Hlc⟩
  ihave %Hγ := watcherMeta_agree _ _ _ _ $$ Hm Hm'
  subst Hγ
  ihave %Hfx : ⌜c.r = r' ∧ c.fcs = fcs'⌝ $$ []
  · iapply watcherFixed_agree
    isplit
    · iexact Hf
    · iexact Hf'
  obtain ⟨hr, hfcs⟩ := Hfx
  subst hr; subst hfcs
  -- the sender's fraction: the channel's events are the sender's (K2e-4)
  ihave %Hag := monoListAuthOwn_agree _ _ _ _ _ $$ Ha' Hq
  ihave #Hcov : covFact γ γc sent c.w rev $$ []
  · iunfold evsWf at Hwf
    icases Hwf with ⟨%L0, #HL0, -, %Hb0, #Hev0⟩
    iunfold covFact
    iexists c.γw, c.r, c.fcs, D, L0, c.d
    iframe Hm Hf HL0
    isplitr
    · ipureintro; exact Hwc
    isplitr
    · icases HDf with ⟨#HDs, -⟩
      iintro !> %dl %hdl
      icases BigSepL.bigSepL_mem_acc hdl $$ HDs with ⟨H, -⟩
      iexact H
    isplitr
    · icases Hev0 with (%Hev0 | ⟨#Hd0, -⟩)
      · ileft; ipureintro; exact HD.1.trans (Hag.2.trans Hev0)
      · iright; iexact Hd0
    ipureintro
    exact ⟨HD.2, Hb0, Hrev.1, Hrev.2.1, Hslo, Hrev.2.2⟩
  iframe Hq Hreg Hcov
  iapply Hback
  iunfold chanWatcher
  iexists c.γw, c.r, c.fcs, evsw', D, d'
  iframe Hm' Hf' Ha' Hwf' Hlc
  iframe #
  ipureintro; exact ⟨Hwc', Hslo, HD⟩

open Iris.ProofMode in
/-- **Every covered watcher** (K1b): `cov_one` for each. -/
theorem cov_list (γ : WsNames) (γc : WatchChanNames) (closed : Bool) (sent : List RespM)
    (L : List Loc) (rev : w64) (q : Qp) :
    ∀ cs : List CovArg, covPre (GF := GF) γ γc rev cs ∗ covAuth q cs ∗
      ghostMapAuth γc.reg 1 (regMap L) ∗
      ([∗list] w ∈ L, chanWatcher γ γc closed sent w) ⊢
    covAuth q cs ∗ ghostMapAuth γc.reg 1 (regMap L) ∗
      ([∗list] w ∈ L, chanWatcher γ γc closed sent w) ∗
      □ ([∗list] c ∈ cs, covFact γ γc sent c.w rev)
  | [] => by
    unfold covPre
    iintro ⟨-, Hq, Hreg, Hws⟩
    iframe Hq Hreg Hws
    iintro !>; iapply BigSepL.bigSepL_nil.2; iempintro
  | c :: cs => by
    unfold covPre covAuth
    iintro ⟨#Hp, Hq, Hreg, Hws⟩
    icases BigSepL.bigSepL_cons.1 $$ Hp with ⟨Hc, Hp'⟩
    icases BigSepL.bigSepL_cons.1 $$ Hq with ⟨Hq1, Hq⟩
    icases cov_one γ γc closed sent L rev q c $$ [$Hc $Hq1 $Hreg $Hws] with ⟨Hq1, Hreg, Hws, #Hcf⟩
    icases cov_list γ γc closed sent L rev q cs $$ [Hq Hreg Hws] with ⟨Hq, Hreg, Hws, #Hcfs⟩
    · unfold covPre covAuth; iframe Hp' Hq Hreg Hws
    iunfold covAuth at Hq
    iframe Hreg Hws
    isplitl [Hq1 Hq]
    · iapply BigSepL.bigSepL_cons.2; iframe Hq1 Hq
    iintro !>
    iapply BigSepL.bigSepL_cons.2
    iframe Hcf Hcfs

open Iris.ProofMode in
/-- The coverage of a response whose covered watchers are `cs`'s. -/
theorem respCov_of_list (γ : WsNames) (γc : WatchChanNames) (pre : List RespM) (x : RespM)
    (cs : List CovArg) (hcov : x.cov = cs.map CovArg.w) (hown : x.evs = [] → x.w ∈ x.cov) :
    □ ([∗list] c ∈ cs, covFact (GF := GF) γ γc pre c.w x.rev) ∗ respCompl γc x ∗ respRev γ pre x ⊢
      respCov γ γc pre x := by
  iintro ⟨#H, #Hc, #Hr⟩
  iunfold respCov
  iframe Hc Hr
  isplitr
  rotate_left
  · ipureintro; exact fun h _ => hown h
  iintro !> %w' %hw'
  rw [hcov] at hw'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw'
  icases BigSepL.bigSepL_mem_acc hc $$ H with ⟨Hc, -⟩
  iexact Hc

/-- **The sent responses' revisions, below the notified log** (K2e-5): with a fraction of the
notified log's authority at `Lx`, every event-less response sent is at most `Lx`'s last. -/
theorem sentAuth_revs (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (q : Qp) (Lx : Log) (hLx : Lx ≠ []) :
    sentAuth (GF := GF) γ γc sent L ∗ monoListAuthOwn γ.wlog q Lx ⊢
      sentAuth γ γc sent L ∗ monoListAuthOwn γ.wlog q Lx ∗
        ⌜∀ y ∈ sent, y.evs = [] → sint.Z y.rev + 1 ≤ (Lx.length : Int)⌝ := by
  unfold sentAuth
  iintro ⟨⟨Ha0, %RI, Hr, %HRI, #Hc⟩, Ha⟩
  ihave #Hl : [∗list] y ∈ sent, revLbOf (GF := GF) γ y $$ []
  · iapply (BigSepL.bigSepL_mono (fun {k y} _ => respCov_rev γ γc (sent.take k) y)) $$ Hc
  icases persistent_entails_right (revLbs_le γ q Lx hLx sent) $$ [$Ha $Hl] with ⟨%H, ⟨Ha, -⟩⟩
  iframe Ha
  isplitl
  · iframe Ha0
    iexists RI
    iframe Hr Hc
    ipureintro; exact HRI
  ipureintro; exact H

/-- **A new response's revision fact** (K2e-5): an event-less one is sent with a fraction of the
notified log's authority at a log whose last is its revision. -/
theorem respRev_new (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (nl : Option (Qp × Log)) (x : RespM)
    (hnl : x.evs = [] → ∃ q Lx, nl = some (q, Lx) ∧ sint.Z x.rev + 1 = (Lx.length : Int))
    (hc : x.compactRev = W64 0) :
    sentAuth (GF := GF) γ γc sent L ∗ notifiedLent γ nl ∗ revApi γ x.rev ⊢
      sentAuth γ γc sent L ∗ notifiedLent γ nl ∗ respRev γ sent x := by
  by_cases he : x.evs = []
  · obtain ⟨q, Lx, rfl, hx⟩ := hnl he
    unfold notifiedLent
    iintro ⟨Hs, ⟨Ha, %hLx⟩, #Hra⟩
    icases sentAuth_revs γ γc sent L q Lx hLx $$ [$Hs $Ha] with ⟨Hs, Ha, %H⟩
    ihave #Hlb := monoListLbOwn_get _ _ _ $$ Ha
    isplitl [Hs]
    · iexact Hs
    isplitl [Ha]
    · isplitl [Ha]
      · iexact Ha
      ipureintro; exact hLx
    iunfold respRev
    isplitl []
    · iright
      ileft
      iexists Lx
      iunfold notifiedLb
      iframe Hlb
      ipureintro
      exact ⟨hx, fun y hy hye => by have := H y hy hye; omega⟩
    isplitl
    · iunfold cmpPermOf; ileft; ipureintro; exact hc
    · iright; iexact Hra
  · iintro ⟨Hs, Ha, #Hra⟩
    iframe Hs Ha
    iunfold respRev
    isplitl []
    · ileft; ipureintro; exact he
    isplitl
    · iunfold cmpPermOf; ileft; ipureintro; exact hc
    · iright; iexact Hra

/-- **What a sent response covers** (persistent; K1b): the coverage of the response at index `k`. -/
theorem sentAuth_cov (γ : WsNames) (γc : WatchChanNames) (sent : List RespM) (L : List Loc)
    (k : Nat) (x : RespM) (hk : sent[k]? = some x) :
    sentAuth (GF := GF) γ γc sent L ⊢ sentAuth γ γc sent L ∗ respCov γ γc (sent.take k) x := by
  unfold sentAuth
  iintro ⟨Ha, %RI, Hr, %HRI, #Hc⟩
  ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun k x => respCov (GF := GF) γ γc (sent.take k) x) hk
    $$ Hc
  iframe Ha Hx
  iexists RI
  iframe Hr Hc
  ipureintro; exact HRI

/-- **A watcher's registration index, named through the stream** (persistent; K1b): the
channel's `chanRegAt`, by the stream's `regi` (`γo.regi = γc.regi`). -/
def streamRegAt (γo : WsStreamNames) (w : Loc) (n : Nat) : IProp GF :=
  ghostMapElem γo.regi w DFrac.discard n

instance streamRegAt_persistent (γo : WsStreamNames) (w : Loc) (n : Nat) :
    Persistent (streamRegAt (GF := GF) γo w n) := by
  unfold streamRegAt; infer_instance

theorem chanRegAt_stream (γo : WsStreamNames) (γc : WatchChanNames) (w : Loc) (n : Nat)
    (h : γo.regi = γc.regi) : chanRegAt (GF := GF) γc w n ⊣⊢ streamRegAt γo w n := by
  unfold chanRegAt streamRegAt; rw [h]; exact .rfl

theorem chanSentLb_stream (γo : WsStreamNames) (γc : WatchChanNames) (l : List RespM)
    (h : γo.sentl = γc.sentl) : chanSentLb (GF := GF) γc l ⊣⊢ streamSentLb γo l := by
  unfold chanSentLb streamSentLb; rw [h]; exact .rfl

/-- The consumer's view: it has received `received` (and, the stream's API view, the same as the
client sees them). -/
def watchConsumer (γc : WatchChanNames) (received : List RespM) : IProp GF :=
  iprop(ghostVar γc.recv (1 : Qp).half received ∗
    ghostVar γc.arcv (1 : Qp).half (received.map RespM.toW))

/-- The watcher `w` (names `γw`) is registered on the channel `ch` (persistent): the channel, its
invariant, and `w` in its set of registered watchers. -/
def watcherChan (γ : WsNames) (w : Loc) (γw : WatcherNames) (ch : Loc) : IProp GF :=
  iprop(isChan ch γw.wc.ch WatchResponse ∗ inv watchN (watchChanInv γ ch γw.wc) ∗
    ghostMapElem γw.wc.reg w DFrac.discard ())

instance watcherChan_persistent (γ : WsNames) (w : Loc) (γw : WatcherNames) (ch : Loc) :
    Persistent (watcherChan (GF := GF) γ w γw ch) := by
  unfold watcherChan; infer_instance

/-! ## The lock invariant -/

/-- What the lock knows of a victim's batch `B` (the watcher's first revision `lo`, its state
`st`): the first revision the batch left out, if any, is the watcher's `minRev` (`syncWatchers`
sets it so), and its events are at or above `lo` and below `minRev` (the victims' loop resends
them as of `minRev - 1`); (#81 (e1)) they span at most `watchBatchMax` revisions (`eventBatch.add`'s
cap: the victims' loop resends the batch whole). -/
def victimBatchOk (lo : Nat) (st : WatcherSt) (B : EventBatch) : Prop :=
  (B.moreRev ≠ W64 0 → B.moreRev = st.minRev) ∧
  (∀ ev ∈ B.evs, (lo : Int) ≤ sint.Z ev.kv.modRev ∧ sint.Z ev.kv.modRev < sint.Z st.minRev) ∧
  (api.evRevs B.evs).length ≤ api.watchBatchMax

/-- What the lock knows of a live watcher's population: a synced one is delivered up to `d`, at
or past its `minRev` (and the notified log: `WsOk.synced_d`), with nothing of its range between
its `minRev` and `d` (its events are also those up to its `minRev`: `notify` sets `minRev` past
every revision with an event of the watcher's range; D22 receiver epochs, S6, for
`watchableStore.Restore`, which moves it to the unsynced group delivered up to its `minRev`); an
unsynced one up to its `minRev`, at most the larger of its first revision and a committed log's
length (until S6 below a committed log's length: a watcher `Restore` moves may be ahead of every
committed log, its start revision in the future); a victim's batch completes its delivered events
up to its `minRev` (`victimBatchOk`). -/
def popFacts (γ : WsNames) (σ : WsState) (w : Loc) (r : WatchRange) (lo : Nat) (st : WatcherSt)
    (evsw : List EvM) (d : Nat) : IProp GF :=
  if (σ.Ws !! w).isSome then
    iprop(⌜(lo : Int) ≤ sint.Z st.minRev ∧ sint.Z st.minRev ≤ d⌝ ∗ evsWf γ r lo evsw d ∗
      evsWf γ r lo evsw (sint.nat st.minRev))
  else if (σ.Wu !! w).isSome then
    iprop(⌜(lo : Int) ≤ sint.Z st.minRev ∧ d = sint.nat st.minRev⌝ ∗ evsWf γ r lo evsw d ∗
      (∃ Lc : Log, idxCert γ.st.idx Lc ∗ ⌜sint.nat st.minRev ≤ max lo Lc.length⌝) ∗
      -- (watches across a compaction, 2026-11-01) a compacted watcher left unsynced (`choose`'s
      -- copy branch) is behind a compaction revision, so behind every later one: `syncWatchers`
      -- never syncs it
      (⌜st.compacted = true⌝ → ∃ c0 : Int, crevLb γ.st.idx c0 ∗ ⌜sint.Z st.minRev < c0⌝))
  else match σ.victimOf w with
    | some B => iprop(⌜(lo : Int) ≤ sint.Z st.minRev ∧ d = sint.nat st.minRev ∧
          victimBatchOk lo st B ∧ B.evs ≠ []⌝ ∗
        evsWf γ r lo (evsw ++ B.evs) d)
    | none => iprop(True)

instance popFacts_persistent (γ : WsNames) (σ : WsState) (w : Loc) (r : WatchRange) (lo : Nat)
    (st : WatcherSt) (evsw : List EvM) (d : Nat) :
    Persistent (popFacts (GF := GF) γ σ w r lo st evsw d) := by
  unfold popFacts
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

/-- A watcher under the lock (at its fraction `q`): its names and fixed fields; live, its
channel, filters, its start revision at or below its first revision `lo`, the lock's parts of its ghosts and its population's facts; else cancelled. -/
def memberRes (γ : WsNames) (q : Qp) (σ : WsState) (w : Loc) (st : WatcherSt) : IProp GF :=
  iprop(∃ (γw : WatcherNames) (r : WatchRange) (fcs : GoSlice),
    ⌜σ.M !! w = some γw⌝ ∗ watcherMeta γ w γw ∗ watcherFixed w r fcs ∗
    if σ.live w then
      watcherChan γ w γw st.ch ∗ watcherFilters γw fcs ∗ ⌜sint.Z r.startRev ≤ (γw.lo : Int)⌝ ∗
      ∃ (evsw : List EvM) (d : Nat), ⌜σ.E !! w = some (evsw, d)⌝ ∗
        monoListAuthOwn γw.evs q.half evsw ∗ dghostVar γw.live (DFrac.own q.half) true ∗
        popFacts γ σ w r γw.lo st evsw d
    else cancelled γw)

theorem popFacts_synced (γ : WsNames) (σ : WsState) (k : Loc) (r : WatchRange) (lo : Nat)
    (st : WatcherSt) (evsw : List EvM) (d : Nat) (h : (σ.Ws !! k).isSome) :
    popFacts (GF := GF) γ σ k r lo st evsw d =
      iprop(⌜(lo : Int) ≤ sint.Z st.minRev ∧ sint.Z st.minRev ≤ d⌝ ∗ evsWf γ r lo evsw d ∗
        evsWf γ r lo evsw (sint.nat st.minRev)) := by
  unfold popFacts; rw [if_pos h]

theorem popFacts_victim (γ : WsNames) (σ : WsState) (k : Loc) (r : WatchRange) (lo : Nat)
    (st : WatcherSt) (evsw : List EvM) (d : Nat) (B : EventBatch) (h1 : (σ.Ws !! k).isSome = false)
    (h2 : (σ.Wu !! k).isSome = false) (h3 : σ.victimOf k = some B) :
    popFacts (GF := GF) γ σ k r lo st evsw d =
      iprop(⌜(lo : Int) ≤ sint.Z st.minRev ∧ d = sint.nat st.minRev ∧ victimBatchOk lo st B ∧
        B.evs ≠ []⌝ ∗ evsWf γ r lo (evsw ++ B.evs) d) := by
  unfold popFacts; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- `memberRes` moves to a state that agrees with it at the watcher. -/
theorem memberRes_congr (γ : WsNames) (q : Qp) (σ σ' : WsState) (w : Loc) (st : WatcherSt)
    (hM : σ'.M = σ.M) (hWs : (σ'.Ws !! w).isSome = (σ.Ws !! w).isSome)
    (hWu : (σ'.Wu !! w).isSome = (σ.Wu !! w).isSome) (hV : σ'.victimOf w = σ.victimOf w)
    (hE : σ'.E !! w = σ.E !! w) (hST : σ'.ST !! w = σ.ST !! w) :
    memberRes (GF := GF) γ q σ w st ⊢ memberRes γ q σ' w st := by
  have hl : σ'.live w = σ.live w := by unfold WsState.live; rw [hWs, hWu, hV, hST]
  unfold memberRes popFacts
  simp only [hM, hl, hWs, hWu, hV, hE]
  exact .rfl

/-- A victim out with the mover (the lock's half of its state; persistent facts). -/
def outRes (γ : WsNames) (σ : WsState) (w : Loc) (st : WatcherSt) : IProp GF :=
  iprop(∃ (γw : WatcherNames) (r : WatchRange) (fcs : GoSlice),
    ⌜σ.M !! w = some γw⌝ ∗ watcherMeta γ w γw ∗ watcherFixed w r fcs)

instance outRes_persistent (γ : WsNames) (σ : WsState) (w : Loc) (st : WatcherSt) :
    Persistent (outRes (GF := GF) γ σ w st) := by
  unfold outRes; infer_instance

/-- A watch token: the right to register one watcher (`watch`, the stream's `Watch`). `New` hands
out `2 ^ 63 - 3` of them: with the budget the lock keeps (`watchBudget`), the watchers with
names stay below `2 ^ 63 - 3`, so a watcher group's interval tree never reaches `2 ^ 63 - 1`
entries (`intervalTree.Insert`'s bound: the tree's count must not wrap). -/
def watchTok (γ : WsNames) : IProp GF := ownToks γ.wt 1

/-- `k` watch tokens. -/
def watchToks (γ : WsNames) (k : Nat) : IProp GF := ownToks γ.wt k

/-- The watcher budget at the fraction `q`, for the watchers with names `M` (every registered
watcher, cancelled or not: `M` only grows): the unspent tokens `n` (the authority's count), with
`M.size + n + 3 ≤ 2 ^ 63`. A registration spends a token and names a watcher; a cancel refunds
nothing. -/
def watchBudget (γ : WsNames) (q : Qp) (M : GMap Loc WatcherNames) : IProp GF :=
  iprop(∃ n : Nat, ownTokAuthDfrac γ.wt (DFrac.own q) n ∗ ⌜GMap.size M + n + 3 ≤ 2 ^ 63⌝)

/-- The budget's bound on the watchers with names. -/
theorem watchBudget_bound (γ : WsNames) (q : Qp) (M : GMap Loc WatcherNames) :
    watchBudget (GF := GF) γ q M ⊢ watchBudget γ q M ∗ ⌜GMap.size M + 3 ≤ 2 ^ 63⌝ := by
  unfold watchBudget
  iintro ⟨%n, Ha, %hb⟩
  isplitl [Ha]
  · iexists n; iframe Ha; ipureintro; exact hb
  ipureintro; omega

/-- **A registration spends a token**: the budget of the watchers with names `M` and a watch
token make the budget of `M` with one more watcher named. -/
theorem watchBudget_spend (γ : WsNames) (M : GMap Loc WatcherNames) (w : Loc)
    (γw : WatcherNames) (hM : M !! w = none) :
    watchBudget (GF := GF) γ 1 M ∗ watchTok γ ⊢ |==> watchBudget γ 1 (<[w := γw]> M) := by
  unfold watchBudget
  iintro ⟨⟨%n, Ha, %hb⟩, Ht⟩
  iunfold watchTok at Ht
  icombine Ha Ht gives %hn
  imod (ownTokAuth_sub 1 γ.wt n) $$ Ha Ht with Ha
  imodintro
  iexists n - 1
  iframe Ha
  ipureintro
  rw [GMap.map_size_insert_None _ _ _ hM]; omega

/-! ### The watch tokens backed by time receipts (D19b's method, 2026-10-18) -/

def watchTokN : Namespace := (nroot .@ "mvcc") .@ "watchTok"

/-- The namespace of the readers' pool a stream's calls of its store draw on (`watchReader`). -/
def watchRdPoolN : Namespace := (nroot .@ "mvcc") .@ "watchRdPool"

/-- **The watch-token pool** (persistent): an invariant holding, for the `a` tokens taken so
far, `a` time receipts, and the `n` tokens left, with `receiptBound GF ≤ a + n + 1`. A token
costs a receipt of the taker's own Go step (`watchTokPool_take`): `a + 1 < receiptBound GF`, so
some token is left. Allocated from `New`'s `2 ^ 63 - 3` tokens (`watchTokPool_alloc`). -/
def watchTokPool (γ : WsNames) : IProp GF :=
  inv watchTokN iprop(∃ a n : Nat, ⧗ a ∗ ownToks γ.wt n ∗ ⌜receiptBound GF ≤ a + n + 1⌝)

instance watchTokPool_persistent (γ : WsNames) : Persistent (watchTokPool (GF := GF) γ) := by
  unfold watchTokPool; infer_instance

/-- The pool from `New`'s tokens, under `receiptBound GF ≤ 2 ^ 63 - 2`. -/
theorem watchTokPool_alloc (γ : WsNames) (E : CoPset) (h : receiptBound GF ≤ 2 ^ 63 - 2) :
    watchToks (GF := GF) γ (2 ^ 63 - 3) ⊢ |={E}=> watchTokPool γ := by
  iintro HW
  iunfold watchToks at HW
  imod receipt_zero (GF := GF) with H0
  unfold watchTokPool
  iapply inv_alloc watchTokN E
  inext
  iexists 0, 2 ^ 63 - 3
  iframe
  ipureintro; omega

/-- **One watch token** off the pool, for a fresh time receipt. -/
theorem watchTokPool_take (γ : WsNames) :
    ⊢ watchTokPool (GF := GF) γ -∗ ⧗ 1 ={⊤}=∗ watchTok γ := by
  iintro #Hp Hr
  unfold watchTokPool
  iinv Hp with ⟨%a, %n, >Ha, >Hn, >%Hb⟩ Hclose
  icases receipt_add_one_lt a $$ [Hr Ha] with ⟨%Hlt, Ha⟩
  · iframe
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  icases ownToks_add_1 1 n' γ.wt $$ Hn with ⟨Hn, Ht⟩
  imod Hclose $$ [Ha Hn] with -
  · inext
    iexists a + 1, n'
    iframe Ha Hn
    ipureintro; omega
  imodintro
  unfold watchTok
  iexact Ht

/-- **The notified log's ghosts** at the lock's fraction `q`: `γ.wlog` at it (the lock's alone,
2026-11-06: until then half, the sole writer holding the other half; under `s.mu` the writer's log
is the lock's by the committed log's authority, `wlogQ_auth_agree`) and `s.mu`'s quarter of the
committed log's authority at it (the outer quarter, `logQ`; unit W-K: the commit happens under
`s.mu` after the notify, so a reader under `s.mu` finds every certified log a prefix of the notified
one, `wlogQ_cert_prefix`). -/
def wlogQ (γ : WsNames) (q : Qp) (L : Log) : IProp GF :=
  iprop(monoListAuthOwn γ.wlog q L ∗ idxLogAuth γ.st.idx q.half.half L)

/-- **Every certified log is a prefix of the notified one** (unit W-K): under `s.mu`, from the
lock's quarter of the committed log's authority. -/
theorem wlogQ_cert_prefix (γ : WsNames) (q : Qp) (L C : Log) :
    wlogQ (GF := GF) γ q L ∗ idxCert γ.st.idx C ⊢ ⌜C <+: L⌝ := by
  unfold wlogQ
  iintro ⟨⟨-, Ha⟩, Hc⟩
  iapply idxLogAuth_cert_prefix $$ [$Ha $Hc]

/-- A mono list's authority, as two halves. -/
theorem monoList_halves (g : GName) (L : Log) :
    monoListAuthOwn (GF := GF) g 1 L ⊣⊢ monoListAuthOwn g (1 : Qp).half L ∗ monoListAuthOwn g (1 : Qp).half L := by
  have h := (monoListAuthOwn_fractional (GF := GF) g L).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- The notified log (the lock's, whole), updated to a longer log. -/
theorem wlog_update (γ : WsNames) (L L' : Log) (h : L <+: L') :
    ⊢ monoListAuthOwn (GF := GF) γ.wlog 1 L ==∗ monoListAuthOwn γ.wlog 1 L' := by
  iintro Hf
  imod monoListAuthOwn_update L' h $$ Hf with ⟨Hf, -⟩
  imodintro; iexact Hf

/-- **Under `s.mu`, the committed log is the notified one** (unit W-K): another fraction of the
committed log's authority agrees with the lock's. -/
theorem wlogQ_auth_agree (γ : WsNames) (q q' : Qp) (L C : Log) :
    wlogQ (GF := GF) γ q L ∗ idxLogAuth γ.st.idx q' C ⊢ ⌜C = L⌝ := by
  unfold wlogQ
  iintro ⟨⟨-, Ha⟩, Hc⟩
  ihave %H := monoListAuthOwn_agree _ _ _ _ _ $$ Hc Ha
  ipureintro; exact H.2

/-- **Vestigial** (per watcher, 2026-11-05): was "no watcher, or no compactor or no duplicate keys"
(`watchNoDup`, M2's F1 and watches across a compaction), which `syncWatchers` took to read exactly;
now each watcher's delivery is exact or `doomed` (`evsWf`), so nothing is needed and the
registration takes no such fact (the frozen `Watch` contract gives none). Kept as `True` in the
lock's body until a cleanup removes the conjunct from its users. -/
def wsWatchFrozen (_γ : WsNames) (_σ : WsState) : IProp GF := iprop(True)

instance wsWatchFrozen_persistent (γ : WsNames) (σ : WsState) :
    Persistent (wsWatchFrozen (GF := GF) γ σ) := by
  unfold wsWatchFrozen; infer_instance

omit package_sem in
/-- With the frozen fact, any state. -/
theorem wsWatchFrozen_of_frozen (γ : WsNames) (σ : WsState) :
    crevFrozen (GF := GF) γ.st ⊢ wsWatchFrozen γ σ := by
  iintro -; iunfold wsWatchFrozen; itrivial

omit package_sem in
/-- Any state. -/
theorem wsWatchFrozen_any (γ : WsNames) (σ : WsState) : ⊢ wsWatchFrozen (GF := GF) γ σ := by
  iunfold wsWatchFrozen; itrivial

omit package_sem in
/-- A step keeps it. -/
theorem wsWatchFrozen_mono (γ : WsNames) (σ σ' : WsState) (_h : σ.M = ∅ → σ'.M = ∅) :
    wsWatchFrozen (GF := GF) γ σ ⊢ wsWatchFrozen γ σ' := by
  iintro -; iunfold wsWatchFrozen; itrivial

omit package_sem in
/-- **An unsynced watcher has names** (review round 1's open check, `WsOk`): `Wu ≠ ∅` gives `M ≠ ∅`
(an unsynced watcher is live, so it has a state, so names), which is why `wsWatchFrozen`'s
`crevFrozen` is there in `syncWatchers`' non-empty branch. -/
theorem wsOk_M_ne_of_Wu (σ : WsState) (h : WsOk σ) (w : Loc)
    (hw : (σ.Wu !! w).isSome) : σ.M ≠ ∅ := by
  intro hM
  have hl : σ.live w := Or.inr (Or.inl hw)
  have := h.st_m w (h.live_st w hl)
  rw [hM] at this
  simp at this


/-- The lock invariant at the state `σ` and the fraction `q`. -/
def watchStoreBody (s : Loc) (γ : WsNames) (q : Qp) (σ : WsState) : IProp GF :=
  iprop("Hσ" ∷ ghostVar γ.wst q σ ∗
    "Hwlog" ∷ wlogQ γ q σ.Lmu ∗
    "#Hcert" ∷ idxCert γ.st.idx σ.Lmu ∗
    "#Hwfz" ∷ wsWatchFrozen γ σ ∗
    "Hsynced" ∷ ownWatcherGroup (syncedAddr s) σ.Ws q ∗
    "Hunsynced" ∷ ownWatcherGroup (unsyncedAddr s) σ.Wu q ∗
    "Hvf" ∷ typedPointsto (victimsAddr s) σ.vs (DFrac.own q) ∗
    "Hvs" ∷ ownSlice σ.vs σ.vbs (DFrac.own q) ∗
    "Hvcap" ∷ ownSliceCap GoMap σ.vs (DFrac.own q) ∗
    "%Hvlen" ∷ ⌜σ.vbs.length = σ.VB.length⌝ ∗
    "Hvbs" ∷ ([∗list] x ∈ σ.vbs.zip σ.VB, ownWatcherBatch x.1 x.2 q) ∗
    "Hst" ∷ ([∗map] w ↦ st ∈ σ.ST, watcherOwn w st q) ∗
    "Hwo" ∷ ([∗map] w ↦ st ∈ σ.Wo, watcherOwn w st q.half) ∗
    "Hmeta" ∷ ghostMapAuth γ.wmeta q σ.M ∗
    "Hwt" ∷ watchBudget γ q σ.M ∗
    "#Hmfix" ∷ ([∗map] w ↦ _γw ∈ σ.M, ∃ (r : WatchRange) (fcs : GoSlice), watcherFixed w r fcs) ∗
    "Hmem" ∷ ([∗map] w ↦ st ∈ σ.ST, memberRes γ q σ w st) ∗
    "#Hout" ∷ ([∗map] w ↦ st ∈ σ.Wo, outRes γ σ w st) ∗
    "%Hok" ∷ ⌜WsOk σ⌝)

/-- **The watchable store's lock's part of the API's ghost state** (the mvcc API, stage 1, strict
M1; `notes/mvcc-api-invariants.md` §1) at fraction `q`: a quarter of `q` of the pending revision,
at `none` (2026-11-05: the watchable `End` notifies and commits under `s.mu`, so no revision is
pending while the lock is free; what `Watch`'s update needs at the registration); and a lower bound of the API's notified log at `Lmu`
(stage 2, per watcher, 2026-11-05: what a doomed watcher's witness and a send's bound take; minted
with the client's authority where the notified log grows, `New`'s and `End`'s notify step). -/
def wsSlot (γ : WsNames) (q : Qp) (Lmu : Log) : IProp GF :=
  iprop(api.pndPart γ.st.api q.half.half none ∗ api.nlLb γ.st.api Lmu)

/-- `s.revMu`'s slot gives a lower bound of the API's compaction revision. -/
theorem slotX_crevLb (γ : StoreNames) (q : Qp) (L : Log) (c : Int) :
    slotX (GF := GF) γ q L c ⊢ slotX γ q L c ∗ api.crevAtLeast γ.api c := by
  unfold slotX; exact api.revMuAbs_crevLb γ.api q L c

/-- The slot's lower bound of the API's notified log. -/
theorem wsSlot_nlLb (γ : WsNames) (q : Qp) (Lmu : Log) :
    wsSlot (GF := GF) γ q Lmu ⊢ wsSlot γ q Lmu ∗ api.nlLb γ.st.api Lmu := by
  unfold wsSlot
  iintro ⟨Hp, #Hn⟩
  iframe Hp Hn

/-- **The lock's parts at the notified log `Lmu`** (D25; the mvcc API, stage 1): the released
length's authority at `Lmu`'s length, and the API's slot (`wsSlot`). -/
def relAuth (γ : WsNames) (q : Qp) (Lmu : Log) : IProp GF :=
  iprop(monoNatAuthOwn γ.rel q Lmu.length ∗ wsSlot γ q Lmu)

/-- The lock's parts at a log equal to the notified log (`watchStoreInv`'s, re-established after a
step that keeps the notified log). -/
theorem relAuth_of_eq (γ : WsNames) (q : Qp) (L1 L2 : Log) (h : L1 = L2) :
    relAuth (GF := GF) γ q L1 ⊢ relAuth γ q L2 := by
  subst h; exact .rfl

/-- **The watchable store's share of its inner store's fields** (D22 receiver epochs, S3,
2026-10-22): `syncWatchers` reads `s.store.b` under the watchable store's `s.mu` and the inner
store's `s.revMu`, not the inner store's `s.mu` (and `store.Restore`, called by
`watchableStore.Restore` under the watchable store's `s.mu`, writes it before taking `s.revMu`):
the quarter `NewStore` returns (`fieldShare`), at the lock's fraction; and (S5a) the watchable
store's deposit ghost at the fraction (`StoreNames.wsd`: `syncWatchers` deposits it in the
readers' pool while it has a slot out, `readerPool_checkout_ws`). -/
def wsFields (s : Loc) (γ : WsNames) (q : Qp) : IProp GF :=
  iprop(∃ st : Loc, s.[watchableStore, go!"store"] ↦□ st ∗ fieldShare st γ.st q.half.half ∗
    ghostVar γ.st.wsd q ())

instance wsFields_fractional (s : Loc) (γ : WsNames) : Fractional (wsFields (GF := GF) s γ) where
  fractional q1 q2 := by
    have hf := fun st => (fieldShare_fractional (GF := GF) st γ.st).fractional q1.half.half q2.half.half
    have hd := (ghostVar_fractional (GF := GF) γ.st.wsd ()).fractional q1 q2
    unfold wsFields
    rw [Qp_half_add, Qp_half_add]
    constructor
    · iintro ⟨%st, #Hst, H, Hd⟩
      icases (hf st).1 $$ H with ⟨H1, H2⟩
      icases hd.1 $$ Hd with ⟨Hd1, Hd2⟩
      isplitl [H1 Hd1]
      · iexists st; iframe Hst H1 Hd1
      · iexists st; iframe Hst H2 Hd2
    · iintro ⟨⟨%st1, #Hst1, H1, Hd1⟩, ⟨%st2, #Hst2, H2, Hd2⟩⟩
      icombine Hst1 Hst2 gives %Heq
      subst Heq
      iexists st1
      iframe Hst1
      isplitl [H1 H2]
      · iapply (hf st1).2
        iframe H1 H2
      iapply hd.2
      iframe Hd1 Hd2

/-- **The lock invariant** of `s.mu` (see the module docstring); D25: with the released length's
authority at the notified log's length (`End` bumps it before notifying, inside its critical
section); D22 receiver epochs, S3: with the share of the inner store's fields (`wsFields`). -/
def watchStoreInv (s : Loc) (γ : WsNames) (q : Qp) : IProp GF :=
  iprop(∃ σ : WsState, watchStoreBody s γ q σ ∗ relAuth γ q σ.Lmu ∗
    wsFields s γ q ∗ ⌜σ.settled ∧ σ.srBelow σ.Lmu.length ∧ σ.unsRst⌝)

/-! ## The store -/

/-- The reader slots a caller lends to the store's calls: the inner store's (`storeReader`) and
one of `s.mu`'s. -/
def watchReader (s st : Loc) (γ : WsNames) : IProp GF :=
  iprop(storeReader st γ.st ∗ sync.ownRWMutex (wsMuAddr s) (watchStoreInv s γ))

/-- `watchReader` of either kind (`storeReaderB`): the watchable contract's `R`. -/
def watchReaderB (s st : Loc) (γ : WsNames) (rt : Bool) : IProp GF :=
  iprop(storeReaderB st γ.st rt ∗ sync.ownRWMutex (wsMuAddr s) (watchStoreInv s γ))

theorem watchReaderB_false (s st : Loc) (γ : WsNames) :
    watchReaderB (GF := GF) s st γ false = watchReader s st γ := rfl

-- `isStopChan`: `InvStore.lean` (2026-10-13: the store's stop channel uses it too).

/-- **The watchable store** `s` over the store `st` (persistent): the inner store and its read
view (`newWatchableStore` points it at `s`: unit 3b; `rev()` reads through it) and write view (at
`s` too: `Put`/`DeleteRange`), the lock's guard, the victims' wake-up
channel (a bag channel, never closed), the stop channel, and the meta map's facts; the inner
store is a watchable store's (`γ.st.watchQ`, unit W-K: `s.mu` holds the outer quarter). -/
def isWatchableStore (s st : Loc) (γ : WsNames) : IProp GF :=
  iprop(∃ (vc stc rv : Loc) (γv : ChanNames),
    "#Hst" ∷ s.[watchableStore, go!"store"] ↦□ st ∗
    "#Hs" ∷ isStore st γ.st ∗
    "#Hrv" ∷ st.[store, go!"ReadView"] ↦□
      (interface.mkOk (go.GoType.PointerType readView.ty) #rv : GoInterface) ∗
    "#Hrvkv" ∷ rv.[readView, go!"kv"] ↦□
      (interface.mkOk (go.GoType.PointerType watchableStore.ty) #s : GoInterface) ∗
    -- (M4, track B, 2026-11-06) the inner store's write view, over `s` (`KV.Put`/`DeleteRange`)
    "#HwvW" ∷ (∃ wv : Loc, st.[store, go!"WriteView"] ↦□
        (interface.mkOk (go.GoType.PointerType writeView.ty) #wv : GoInterface) ∗
      wv.[writeView, go!"kv"] ↦□
        (interface.mkOk (go.GoType.PointerType watchableStore.ty) #s : GoInterface)) ∗
    "#Hmu" ∷ sync.isRWMutexGuard (wsMuAddr s) (watchStoreInv s γ) ∗
    "#Hvc" ∷ s.[watchableStore, go!"victimc"] ↦□ vc ∗
    "#Hvcb" ∷ isChanBag (V := Unit) γv vc (fun _ => iprop(True)) ∗
    "#Hstopc" ∷ s.[watchableStore, go!"stopc"] ↦□ stc ∗
    "#Hstop" ∷ isStopChan stc ∗
    -- (M2, `notes/m2-plan.md`, S1) the inner store never compacted, as `newWatchableStore` makes
    -- it (`crevFrozen_alloc`): what `syncWatchers`' snapshot (`rangeEvents`) needs, which until M2
    -- the store's reader carried; (M2, the storage side, P3) by the mode: in compaction mode not
    -- (`wsFrozenM`), and `syncWatchers` finds it with a watcher instead (`wsWatchFrozen`)
    "#Hfrz" ∷ wsFrozenM γ.st ∗
    "%Hwq" ∷ ⌜γ.st.watchQ = true⌝)

/-- **A holder of a watchable store's `s.mu` finds the inner store's `s.revMu` not restoring**
(its share of the inner store's fields has the restoring flag down; D22 receiver epochs, S3), at
some physical names (S5b: the current ones; the body's logical parts are the store's names'). -/
theorem revMuInv_open_ws (s st : Loc) (γ : WsNames) (q : Qp) :
    s.[watchableStore, go!"store"] ↦□ st ∗ revMuInv (GF := GF) st γ.st q ∗ wsFields s γ 1 ⊢
      (∃ γp : StoreNames, revMuBody st γ.st γp q ∗ revMuTok γ.st γp q) ∗ wsFields s γ 1 := by
  iintro ⟨#Hst, H, Hw⟩
  iunfold wsFields at Hw
  icases Hw with ⟨%st', #Hst', Hf, Hd⟩
  icombine Hst Hst' gives %Heq
  subst Heq
  iunfold fieldShare at Hf
  icases Hf with ⟨%p, %o, Hf⟩
  iunfold fieldShareAt at Hf
  iNamed Hf
  withPhys_simp
  icases revMuInv_open st γ.st q _ $$ [H Hfrst] with ⟨⟨%γp, H, Htk⟩, Hfrst⟩
  · iframe H Hfrst
  -- the whole deposit ghost excludes a lag (M2's item 15)
  icases revMuBodyL_wsd st γ.st γp q $$ [$H $Hd] with ⟨H, Hd⟩
  isplitl [H Htk]
  · iexists γp; iframe H Htk
  iunfold wsFields
  iexists st
  iframe Hst Hd
  iunfold fieldShare
  iexists p, o
  iunfold fieldShareAt
  simp only [named]
  withPhys_simp
  iframe Hcur Hflds Hfrst Hph

instance isWatchableStore_persistent (s st : Loc) (γ : WsNames) :
    Persistent (isWatchableStore (GF := GF) s st γ) := by
  unfold isWatchableStore; simp only [named]; infer_instance

omit package_sem in
/-- **The frozen fact of an off store** (persistent; internal: clients use
`isWatchableStore_noCompactor`). -/
theorem isWatchableStore_frozen (s st : Loc) (γ : WsNames) (h : γ.st.cm = false) :
    isWatchableStore (GF := GF) s st γ ⊢ crevFrozen γ.st := by
  unfold isWatchableStore
  iintro ⟨%vc, %stc, %rv, %γv, H⟩
  iNamed H
  iapply (wsFrozenM_off γ.st h).1 $$ Hfrz

omit package_sem in
/-- **The watchable store's inner store** (a law, so the server's glue does not unfold the
predicate). -/
theorem isWatchableStore_isStore (s st : Loc) (γ : WsNames) :
    isWatchableStore (GF := GF) s st γ ⊢ isStore st γ.st := by
  unfold isWatchableStore
  iintro ⟨%vc, %stc, %rv, %γv, H⟩
  iNamed H
  iexact Hs

/-- A store's bound on the time receipts (`isStore`'s `Hrb`). -/
theorem isStore_rb (s : Loc) (γ : StoreNames) : isStore (GF := GF) s γ ⊢ ⌜receiptBound GF ≤ 2 ^ 48⌝ := by
  unfold isStore
  iintro ⟨%le, %lg, %scfg, %shs, H⟩
  iNamed H
  ipureintro; exact Hrb

/-- A watchable store's bound on the time receipts. -/
theorem isWatchableStore_rb (s st : Loc) (γ : WsNames) :
    isWatchableStore (GF := GF) s st γ ⊢ ⌜receiptBound GF ≤ 2 ^ 48⌝ := by
  iintro #H
  ihave #Hs := isWatchableStore_isStore s st γ $$ H
  iapply isStore_rb st γ.st $$ Hs

omit package_sem in
/-- **The inner store's read view, over the watchable store** (a law, so the server's glue does not
unfold the predicate). -/
theorem isWatchableStore_readView (s st : Loc) (γ : WsNames) :
    isWatchableStore (GF := GF) s st γ ⊢
      ∃ rv : Loc, st.[store, go!"ReadView"] ↦□
          (interface.mkOk (go.GoType.PointerType readView.ty) #rv : GoInterface) ∗
        isReadView rv st γ.st := by
  unfold isWatchableStore
  iintro ⟨%vc, %stc, %rv, %γv, H⟩
  iNamed H
  iexists rv
  iframe Hrv
  iunfold isReadView
  iexists _
  iframe Hrvkv Hs
  iunfold kvOver; iright; iexists s; iframe Hst; ipureintro; rfl

omit package_sem in
/-- **An off store has no compactor** (persistent; the law the watch server's exports, v3rpc's
`isWatchServer_noCompactor`). -/
theorem isWatchableStore_noCompactor (s st : Loc) (γ : WsNames) (h : γ.st.cm = false) :
    isWatchableStore (GF := GF) s st γ ⊢ noCompactor γ.st :=
  (isWatchableStore_frozen s st γ h).trans (noCompactor_of_frozen γ.st)

/-- **A creator that will not compact freezes the store** (M2, the storage side, review round 1's
S5; any mode): with the authority's half it was handed (`crevRightM`, in compaction mode, mvcc's
assumed backend's included) or the frozen fact the store already has (off), the "no compactor"
fact, so that it can watch (the create token's). In compaction mode it spends the half: such a
creator gives up compacting. -/
theorem noCompactor_of_new (s st : Loc) (γ : WsNames) (E : CoPset) :
    isWatchableStore (GF := GF) s st γ ∗ crevRightM γ.st ={E}=∗ noCompactor γ.st := by
  iintro ⟨#Hws, Hcr⟩
  by_cases h : γ.st.cm = true
  · unfold crevRightM
    simp only [h, ↓reduceIte]
    imod crevFrozen_alloc γ.st E $$ Hcr with #Hf
    imodintro
    iapply noCompactor_of_frozen $$ Hf
  · imodintro
    iapply isWatchableStore_noCompactor s st γ (by simpa using h) $$ Hws

/-- **What a registration says of the watcher `w`** (persistent; the store's `IWF`): its
names (`watcherMeta`), its fixed fields (range `r`, filters `fcs`), and its first revision `lo`:
the start revision, or, for a start revision `0`, the length of a committed log `C` at the
registration (`idxCert`: the next revision the store will commit); and (unit W-K) its
registration index on its channel (`chanRegAt`). -/
def watcherIs (γ : WsNames) (w : Loc) (r : WatchRange) (fcs : GoSlice) (lo : Nat) : IProp GF :=
  iprop(∃ (γw : WatcherNames) (C : Log), watcherMeta γ w γw ∗ watcherFixed w r fcs ∗
    idxCert γ.st.idx C ∗ (∃ n : Nat, chanRegAt γw.wc w n) ∗
    ⌜γw.lo = lo ∧ lo = if r.startRev = W64 0 then C.length else (sint.Z r.startRev).toNat⌝)

instance watcherIs_persistent (γ : WsNames) (w : Loc) (r : WatchRange) (fcs : GoSlice)
    (lo : Nat) : Persistent (watcherIs (GF := GF) γ w r fcs lo) := by
  unfold watcherIs; infer_instance

/-- **The store's registration callback** (2026-11-05; the stream's `Watch` gives it, `watch`
runs it at the registration): for the new watcher `w` of the range `rg` and the filters' predicates
`fs` (saved under `fg`), from the first revision `lo` (its start revision, or for `0` the length
of the committed log `C`), run with the stream's channel invariant open (its history `l`) and the
store's state in hand (`s.revMu`'s part of the API's view at `C`, the watch lock's pending
revision at `none`): it appends the registration to the history, records `rg.id` for `w` in the
channel's id map and makes `Back w`, giving the store's parts back. -/
def regCb (γ : WsNames) (ch : GoChan) (γc : WatchChanNames) (rg : WatchRange)
    (fs : List (EvM → Bool)) (Back : Loc → IProp GF) : IProp GF :=
  iprop(∀ (w : Loc) (fg : GName) (lo : Nat) (l : List api.sent.SEv)
      (dec : GName → List (EvM → Bool)) (recv : List api.WResp) (C : Log) (c : Int) (q q2 : Qp),
    ⌜w ≠ null ∧ lo = (if rg.startRev = W64 0 then C.length else (sint.Z rg.startRev).toNat)⌝ -∗
    api.savedFilters fg fs -∗ api.chanApiAt (wsAbsOf γ ch γc) l dec recv -∗
    api.revMuAbs γ.st.api q C c -∗ api.pndPart γ.st.api q2 none -∗
    |={⊤ \ ↑watchN}=> ∃ dec' : GName → List (EvM → Bool), chanIdAssigned γc rg.id w ∗ Back w ∗
      api.chanApiAt (wsAbsOf γ ch γc) (l ++ [.reg rg.id rg fg lo]) dec' recv ∗
      api.revMuAbs γ.st.api q C c ∗ api.pndPart γ.st.api q2 none)

/-- The store's choices for the stream's contract (`isWatchable`): a watcher of the store
(`IW`), cancelled (`WC`), nothing of the channel (`C`: the close right has its invariant),
filters deciding predicates (`F`), the close right (`CR`: the channel, its invariant, the
stream's half of the registered watchers), the reader slots (`R`) and a watch token (`T`: a
registration's cost, `watchTok`; and, M2's storage side, review round 1's F1, the user's: the "no
compactor" fact, `noCompactor`, so that a watcher is registered only by a caller that shows the
store frozen: no watchers in compaction mode), and what a registration says of its watcher (`IWF`:
`watcherIs`). -/
def storeWatchParams (s st : Loc) (γ : WsNames) : WatchParams GF where
  IW w := iprop(∃ (γw : WatcherNames) (r : WatchRange) (fcs : GoSlice),
    watcherMeta γ w γw ∗ watcherFixed w r fcs ∗ ⌜0 ≤ sint.Z r.startRev ∧ r.id ≠ W64 (-1)⌝ ∗
    ⌜γw.now = false → (γw.lo : Int) ≤ sint.Z r.startRev⌝)
  WC w := iprop(∃ γw : WatcherNames, watcherMeta γ w γw ∗ cancelled γw)
  C _ := iprop(True)
  FI := filtersImpl
  RegCb := regCb γ
  RevCb := readCb γ.st
  CR ch γc L := iprop(isChan ch γc.ch WatchResponse ∗
    inv watchN (watchChanInv γ ch γc) ∗ ghostVar γc.regl (1 : Qp).half L)
  R := watchReaderB s st γ
  T := watchTok γ
  IWF := watcherIs γ
  OC w γc := iprop(∃ γw : WatcherNames, watcherMeta γ w γw ∗ ⌜γw.wc = γc⌝)
  WS w := iprop(∃ γw : WatcherNames, watcherMeta γ w γw)
  IW_pers _ := by infer_instance
  WC_pers _ := by infer_instance
  C_pers _ := by infer_instance
  FI_pers _ _ := by infer_instance
  IWF_pers _ _ _ _ := by infer_instance
  OC_pers _ _ := by infer_instance
  WS_pers _ := by infer_instance

/-! ## The write transaction -/

/-- The revision tokens a writer at the committed log `L` finds (every one not spent). -/
def wBudget (L : Log) : Nat := 2 ^ 63 - 3 - L.length

/-- The write transaction `s.Write` returns (`tw`, a `watchableStoreTxnWrite`): its fields, the
inner transaction (`isTxnWrite` of `metricsTxnWrite` `mw`) over the inner store `st`, and its
log's certificate (2026-11-06: no sole writer's tokens or notified-log half; the inner store's
writer state keeps the tokens, the lock the notified log). The struct is
read-only (Go never writes it after `Write`; unit N4, D14a: the txn package's functions take the
wrapper as an interface value over `mw`, `KVView.lean`'s `twWrap`). -/
def isWatchTxnWrite (tw s st : Loc) (γ : WsNames) (trace : Loc) (ilog : Log) (pend : List Change)
    (puts deletes putSize : w64) (crev : Int) (ld : Bool := false) : IProp GF :=
  iprop(∃ mw : Loc,
    "#Htw" ∷ tw ↦□ ({ TxnWrite' := interface.mkOk (go.GoType.PointerType metricsTxnWrite.ty) #mw,
                      s' := s } : watchableStoreTxnWrite) ∗
    "#Hws" ∷ isWatchableStore s st γ ∗
    "Htx" ∷ isTxnWrite mw st γ.st trace ilog pend puts deletes putSize crev (ld := ld) ∗
    "#Hcert" ∷ idxCert γ.st.idx ilog)

/-- **The lessor's delete under the watchable write transaction's lock** (leases T3, 2026-10-25;
`storeTxnWriteIs_leaseDel`): the transaction's batch transaction `bt` deletes a key of the
`Lease` bucket, with the store's right to write the tracked buckets; the transaction is then one
whose lock token only `Unlock` takes (`ld`), which `watchableStoreTxnWrite.End` takes. -/
theorem isWatchTxnWrite_leaseDel (tw s st : Loc) (γ : WsNames) (trace : Loc) (ilog : Log)
    (pend : List Change) (puts deletes putSize : w64) (crev : Int) :
    isWatchTxnWrite (GF := GF) tw s st γ trace ilog pend puts deletes putSize crev ⊢
      ∃ bt : GoInterfaceOk, storeBt γ.st bt ∗ ∀ (b : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac)
          (r : GMap GoString backend.BktData) (Φ : val → IProp GF),
        globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ b -∗ key ↦*{dq} k -∗
        storeRb γ.st r -∗
        ▷ (isWatchTxnWrite tw s st γ trace ilog pend puts deletes putSize crev true -∗ key ↦*{dq} k -∗
          storeRb γ.st (rbDel r leaseName k) -∗ Φ #()) -∗
        WP (App (App (Val #(methods bt.ty go!"UnsafeDelete" bt.v)) (Val #b)) (Val #key)) {{ Φ }} := by
  iintro H
  iunfold isWatchTxnWrite at H
  iNamed H
  icases isTxnWrite_leaseDel mw st γ.st trace ilog pend puts deletes putSize crev _ $$ Htx
    with ⟨%bt, #HbtB, Hd⟩
  iexists bt
  isplitr
  · iexact HbtB
  iintro %b %key %k %dq %r %Φ #HL Hkey Hrb HΦ
  iapply Hd $$ %b %key %k %dq %r %Φ HL Hkey Hrb
  inext
  iintro Htx Hkey Hrb
  iapply HΦ $$ [Htx] Hkey Hrb
  iunfold isWatchTxnWrite
  iexists mw
  simp only [named]
  iframe Htx
  iframe #

/-- **The watchable write transaction's batch transaction is the backend's** (`storeBt`),
keeping the transaction (leases T3: `Revoke` calls the lessor's `le.b.BatchTx()` with it). -/
theorem isWatchTxnWrite_bt (tw s st : Loc) (γ : WsNames) (trace : Loc) (ilog : Log)
    (pend : List Change) (puts deletes putSize : w64) (crev : Int) (ld : Bool) :
    isWatchTxnWrite (GF := GF) tw s st γ trace ilog pend puts deletes putSize crev ld ⊢
      isWatchTxnWrite tw s st γ trace ilog pend puts deletes putSize crev ld ∗
        ∃ bt : GoInterfaceOk, storeBt γ.st bt := by
  iintro H
  iunfold isWatchTxnWrite at H
  iNamed H
  irename Htw => Hwtw
  irename Hcert => Hwcert
  iunfold isTxnWrite at Htx
  icases Htx with ⟨%tw', %ranges, Hmw, Htw', Htrc⟩
  iunfold storeTxnWriteIs at Htw'
  icases Htw' with ⟨%ti, %bt, %Locked, %chs, %ps, %ntok, %Pw, %fw, %Dep, Hst⟩
  iNamed Hst
  isplitl
  · iunfold isWatchTxnWrite
    iexists mw
    simp only [named]
    iframe Hwtw Hws Hwcert
    iunfold isTxnWrite
    iexists tw', ranges
    iframe Hmw Htrc
    iunfold storeTxnWriteIs
    iexists ti, bt, Locked, chs, ps, ntok, Pw, fw, Dep
    simp only [named]
    iframe
    iframe #
    ipureintro; exact ⟨Hbudget, Hps, Hne, Hsh, Htrnn, Hcrev⟩
  iunfold storeBtWith at HbtB
  icases HbtB with ⟨#Hbt, -⟩
  iexists bt; iexact Hbt

/-- **The range deleter `rd`** of the watchable store `s` (inner store `st`, names `γ`;
persistent; leases T3, L2d (iii), 2026-10-25): `newWatchableStore` gives the lessor the closure
`func() lease.TxnDelete { return s.Write(traceutil.TODO()) }`, which, called with what
`watchableStore.Write` takes (a reader's slot, the write token, the post-lock hook run on the
caller's `Pre`), opens a watchable write transaction on a fresh trace at the store's committed log
and returns it as a `lease.TxnDelete` (the lessor's `Revoke` deletes the lease's keys through it);
not `nil` (`Revoke` tests it). -/
def rdIs (rd : GoFunc) (s st : Loc) (γ : WsNames) : IProp GF :=
  iprop(⌜rd ≠ func.nil⌝ ∗ □ (∀ (P Pre Q : IProp GF) (f : val) (G : IProp GF),
    {{ storeReader st γ.st ∗ storeWT γ.st ∗
        hookIs γ.st P f ∗ Pre ∗ □ ({{ P ∗ Pre }} (App (Val f) (Val #())) {{ RET #(); Q }}) ∗
        G ∗ □ (slotF γ.st ∗ G -∗ False) }}
      (App (Val #rd) (Val #()))
    {{ (tw trace : Loc), RET #(interface.mkOk (go.GoType.PointerType watchableStoreTxnWrite.ty) #tw);
        (∃ (L : Log) (crev : Int), isWatchTxnWrite tw s st γ trace L [] (W64 0) (W64 0) (W64 0) crev) ∗
        Q ∗ hookIs γ.st P f ∗ G }}))

instance rdIs_persistent (rd : GoFunc) (s st : Loc) (γ : WsNames) :
    Persistent (rdIs (GF := GF) rd s st γ) := by
  unfold rdIs; infer_instance

open Iris.ProofMode in
/-- **Two watchable stores over one inner store are one** (persistent facts only): the inner store's
`ReadView` field names one read view, whose `kv` names its watchable store. (2026-11-04, the lease-expiry plan's step 2: moved from
`etcdserver/SnapApplyOpen.lean`, for `newWatchableStore`'s range deleter at any names.) -/
theorem isWatchableStore_agree
    (s1 s2 st : Loc) (γ1 γ2 : mvcc.WsNames) :
    mvcc.isWatchableStore (GF := GF) s1 st γ1 ∗ mvcc.isWatchableStore s2 st γ2 ⊢ ⌜s1 = s2⌝ := by
  iintro ⟨H1, H2⟩
  iunfold mvcc.isWatchableStore at H1 H2
  icases H1 with ⟨%vc1, %stc1, %rv1, %γv1, H1⟩
  icases H2 with ⟨%vc2, %stc2, %rv2, %γv2, H2⟩
  iNamed H1
  icases H2 with ⟨-, -, #Hrv', #Hrvkv', -⟩
  icombine Hrv Hrv' gives %Heq
  have h1 : rv1 = rv2 := by
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at Heq
    exact GoGlobalContext.intoVal_inj_loc Heq
  subst h1
  icombine Hrvkv Hrvkv' gives %Heq2
  ipureintro
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at Heq2
  exact GoGlobalContext.intoVal_inj_loc Heq2


/-- **A key-value a range returned, fixed for good** (`sendWatch`'s `PrevKv`): `kvPtrIs true` (fresh, owned,
its unknown fields nil) as `kvPtrFixed`. -/
theorem kvPtrIs_fixed (p : Loc) (kv : EtcdKv) (E : CoPset) :
    kvPtrIs (GF := GF) true p kv ⊢ |={E}=> kvPtrFixed p kv := by
  unfold kvPtrIs
  simp only [↓reduceIte]
  iintro ⟨%ks, %st, %sc, #Hks, %vs, #Hvs, Hp⟩
  iapply (kvPtrFixed_intro p st ks vs sc kv DFrac.discard DFrac.discard E)
  iframe Hp Hks Hvs

end reprs

end mvcc
end EtcdGrove
end Perennial

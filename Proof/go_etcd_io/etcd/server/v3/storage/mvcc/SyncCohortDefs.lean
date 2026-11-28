/-
`watchableStore.syncWatcherCohort` (etcd-io/etcd#22304): the lock's parts it changes, the store's
context it scans in, and what it needs and keeps of the lock's state. Lean-first; see
`watchableStore__syncWatcherCohort.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncCompactLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

/-- **A cohort's batch** (`sw_memberBatch_cases` with the scan's end `hi` at or below the
committed log's length: `syncWatcherCohort` scans `[minRev, maxScanRev)`). -/
theorem sw_memberBatch_cases_hi (C : Log) (hwf : LogWf' C) (hlen : C.length < 2 ^ 63)
    (hcs : ∀ cs ∈ C, cs.length < 2 ^ 63) (W : GMap Loc WatchRange) (P : KvEnt → Bool) (c : Int)
    (minRev hi : Nat) (hhi : hi ≤ C.length) (hP1 : ∀ e ∈ logEnts C minRev hi, c < sint.Z e.rev.main → P e = true)
    (hP2 : (c = -1 ∨ oneChangePerKeyAt C c) → ∀ e ∈ logEnts C minRev hi, P e = true)
    (r : WatchRange) (st : WatcherSt) (lo : Nat)
    (hcov : ∀ ev : EvM, r.covers ev.kv.key = true → wgCovers W ev.kv.key = true)
    (hmin : (minRev : Int) ≤ sint.Z st.minRev) (hc : c ≤ sint.Z st.minRev)
    (hlo : (lo : Int) ≤ sint.Z st.minRev) :
    (memberBatch r st (entsEvents W ((logEnts C minRev hi).filter P)) = none ∧
        (watchEvents C r (sint.nat st.minRev) hi = [] ∨ ¬ api.onceUpTo C lo c)) ∨
      ∃ B : EventBatch, memberBatch r st (entsEvents W ((logEnts C minRev hi).filter P)) =
          some B ∧ B.evs ≠ [] ∧
        ((B.moreRev = W64 0 ∧ (B.evs = watchEvents C r (sint.nat st.minRev) hi ∨
            (¬ api.onceUpTo C lo c ∧
              List.Sublist B.evs (watchEvents C r (sint.nat st.minRev) hi)))) ∨
         (∃ M : Nat, B.moreRev = W64 (M : Int) ∧ sint.nat st.minRev < M ∧ M < hi ∧
            (B.evs = watchEvents C r (sint.nat st.minRev) M ∨
              (¬ api.onceUpTo C lo c ∧
                List.Sublist B.evs (watchEvents C r (sint.nat st.minRev) M))))) := by
  generalize hevm : entsEvents W ((logEnts C minRev hi).filter P) = evm
  have hall : entsEvents W (logEnts C minRev hi) =
      (logEvents C minRev hi).filter (fun ev => wgCovers W ev.kv.key) :=
    by
      have := entsEvents_logEnts C hwf hlen hcs W minRev hi hhi (fun _ => true)
        (fun _ _ => rfl)
      rwa [List.filter_eq_self.2 (fun _ _ => rfl)] at this
  by_cases hex : (c = -1 ∨ oneChangePerKeyAt C c) ∨ c < sint.Z st.minRev
  · -- the scan kept every entry the member reads: its exact batch
    have hb : memberBatch r st evm =
        memberBatch r st ((logEvents C minRev hi).filter (fun ev => wgCovers W ev.kv.key)) := by
      rw [← hevm]
      rcases hex with hnd | hlt
      · rw [entsEvents_logEnts C hwf hlen hcs W minRev hi hhi P (hP2 hnd)]
      · rw [memberBatch_filter_above C hwf hlen hcs minRev hi hhi W P c hP1 r st hlt,
          hall]
    rw [hb]
    rcases memberBatch_logEvents C hwf hlen hcs r st _ minRev hi hcov hmin hhi with
      ⟨h1, h2⟩ | ⟨B, h1, h2, ⟨h3, h4⟩ | ⟨M, h3, h4, h5, h6⟩⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨B, h1, h2, Or.inl ⟨h3, Or.inl h4⟩⟩
    · exact Or.inr ⟨B, h1, h2, Or.inr ⟨M, h3, h4, h5, Or.inl h6⟩⟩
  · -- reading from `c`, which changes a key twice: a sub-list, the member doomed
    have hceq : sint.Z st.minRev = c := by omega
    have hnd : ¬ oneChangePerKeyAt C c := fun h => hex (Or.inl (Or.inr h))
    have hDm : ¬ api.onceUpTo C lo c := by
      intro hon
      apply hnd
      intro cs hc0 hcs'
      have := hon c.toNat (by omega) (by omega)
      rwa [List.getD_eq_getElem?_getD, hcs'] at this
    have hsub : List.Sublist (evm.filter fun ev =>
        r.covers ev.kv.key && decide (sint.Z st.minRev ≤ sint.Z ev.kv.modRev))
        (watchEvents C r (sint.nat st.minRev) hi) := by
      rw [← logEvents_member_filter C hlen r st _ minRev hi hcov hmin, ← hall, ← hevm]
      apply List.Sublist.filter
      unfold entsEvents
      exact (List.filter_sublist.map _).filter _
    rcases memberBatch_sublist C hlen r st evm hi hhi hsub with
      h1 | ⟨B, h1, h2, ⟨h3, h4⟩ | ⟨M, h3, h4, h5, h6⟩⟩
    · exact Or.inl ⟨h1, Or.inr hDm⟩
    · exact Or.inr ⟨B, h1, h2, Or.inl ⟨h3, Or.inr ⟨hDm, h4⟩⟩⟩
    · exact Or.inr ⟨B, h1, h2, Or.inr ⟨M, h3, h4, h5, Or.inr ⟨hDm, h6⟩⟩⟩


section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The parts of the lock invariant at `σ` (`watchStoreBody`, fraction 1) that a cohort's sync
changes: the synced and unsynced groups, the victims slice and batches, the watchers' states and
resources. -/
def swHeld (s : Loc) (γ : WsNames) (σ : WsState) : IProp GF :=
  iprop("Hsynced" ∷ ownWatcherGroup (syncedAddr s) σ.Ws ∗
    "Hunsynced" ∷ ownWatcherGroup (unsyncedAddr s) σ.Wu ∗
    "Hvf" ∷ typedPointsto (victimsAddr s) σ.vs (DFrac.own 1) ∗
    "Hvs" ∷ ownSlice σ.vs σ.vbs (DFrac.own 1) ∗
    "Hvcap" ∷ ownSliceCap GoMap σ.vs (DFrac.own 1) ∗
    "%Hvlen" ∷ ⌜σ.vbs.length = σ.VB.length⌝ ∗
    "Hvbs" ∷ ([∗list] x ∈ σ.vbs.zip σ.VB, ownWatcherBatch x.1 x.2 1) ∗
    "Hst" ∷ ([∗map] w ↦ st ∈ σ.ST, watcherOwn w st) ∗
    "Hmem" ∷ ([∗map] w ↦ st ∈ σ.ST, memberRes γ 1 σ w st))

/-- What a cohort's scan reads under `s.mu` and `s.store.revMu` (read) at the committed log `C`
and compaction revision `cQ` (the store's objects `o` at the physical names `p`): the watchable
and inner stores, the current objects' facts, the committed log's certificates, the API's notified
log and the release lower bound at `C`, and the doomed witness of a watcher reading from `cQ`. -/
def swScanCtx (s st : Loc) (γ : WsNames) (p : PhysNames) (o : StoreObjs) (C : Log) (cQ : Int) :
    IProp GF :=
  iprop(isWatchableStore s st γ ∗ isStore st γ.st ∗ physOk st (γ.st.withPhys p) o ∗
    idxCert γ.st.idx C ∗ certOk γ.st C ∗ api.nlLb γ.st.api C ∗ relLb γ C.length ∗
    □ (∀ lo : Nat, ⌜¬ api.onceUpTo C lo cQ⌝ -∗ doomed γ lo))

instance swScanCtx_persistent (s st : Loc) (γ : WsNames) (p : PhysNames) (o : StoreObjs) (C : Log)
    (cQ : Int) : Persistent (swScanCtx (GF := GF) s st γ p o C cQ) := by
  unfold swScanCtx; infer_instance

end defs

/-- **What a cohort's sync needs of the lock's state** `σ` (committed log `C`, compaction revision
`cQ`) for the cohort `Wc` scanned from `minRev` to `maxScanRev`: the lock's facts, settled; the
scan's bounds; the cohort's members unsynced (with their ranges), at or past `minRev` and `cQ`,
not compacted, below the scan's end unless it reaches the current revision, and at most past a
committed log's length by their first revision. -/
structure CohortPre (σ : WsState) (C : Log) (cQ : Int) (Wc : GMap Loc WatchRange)
    (minRev maxScanRev : w64) : Prop where
  ok : WsOk σ
  set : σ.settled
  lmu : σ.Lmu = C
  ne : C ≠ []
  mb : GMap.size σ.M + 3 ≤ 2 ^ 63
  clen : C.length < 2 ^ 63
  cq : -1 ≤ cQ ∧ cQ < C.length
  mr : 0 ≤ sint.Z minRev ∧ cQ ≤ sint.Z minRev
  ms : 0 ≤ sint.Z maxScanRev ∧ sint.Z maxScanRev ≤ C.length
  sub : ∀ w r, Wc !! w = some r → σ.Wu !! w = some r
  mem : ∀ w st, (Wc !! w).isSome → σ.ST !! w = some st →
    sint.Z minRev ≤ sint.Z st.minRev ∧ cQ ≤ sint.Z st.minRev ∧ st.compacted = false ∧
    (sint.Z maxScanRev ≠ C.length → sint.Z st.minRev < sint.Z maxScanRev) ∧
    ∀ γw, σ.M !! w = some γw → sint.nat st.minRev ≤ max γw.lo C.length

/-- **What a cohort's sync leaves**: the lock's state `σ'` from `σ`, with the same notified log,
watchers out and names, its facts, settled; the watchers outside the cohort untouched; the
cohort's members left unsynced below the committed log's length. -/
structure CohortPost (σ σ' : WsState) (C : Log) (Wc : GMap Loc WatchRange) : Prop where
  lmu : σ'.Lmu = σ.Lmu
  wo : σ'.Wo = σ.Wo
  m : σ'.M = σ.M
  ok : WsOk σ'
  set : σ'.settled
  rest : ∀ k, Wc !! k = none → σ'.ST !! k = σ.ST !! k ∧ σ'.Wu !! k = σ.Wu !! k ∧
    σ'.Ws !! k = σ.Ws !! k ∧ σ'.E !! k = σ.E !! k ∧ σ'.victimOf k = σ.victimOf k
  uns : ∀ k st, (Wc !! k).isSome → (σ'.Wu !! k).isSome → σ'.ST !! k = some st →
    sint.Z st.minRev < C.length

end mvcc
end EtcdGrove
end Perennial

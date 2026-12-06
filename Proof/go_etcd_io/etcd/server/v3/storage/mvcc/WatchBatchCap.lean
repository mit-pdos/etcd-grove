/-
**A watcher batch spans at most `watchBatchMax` revisions** (#81, the Watch reply bound's step W5, item (e1);
2026-12-06; plan `grpc/s14w/WATCH-PLAN.md` §3 (e1)). Lean-first (no Rocq counterpart). Pure.

`eventBatch.add` (`ebAdd`) counts a revision when an event's mod revision is above the last event's, and drops
the event once the count would pass `watchBatchMaxRevs` (1000). Over events in revision order (`RevSorted`: a
member's events of `rangeEvents`, `logEvents_sorted`), an event it appends without counting is at the last
event's revision, so the batch's distinct revisions (`api.evRevs`, `eraseDups` of the mod revisions) are at
most its count, and at most 1000 (`ebCap`, kept by `ebCap_add`). `memberBatch_evRevs_le`: every member's batch
(`newWatcherBatch`'s, `memberBatch`) of events in revision order. The count is over `eraseDups` (the
API's `evRevs`): a batch's events are in revision order, so its distinct revisions are its runs.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncModel
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiState

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

/-- Appending an event adds a distinct revision exactly when its revision is new. -/
theorem evRevs_snoc (l : List EvM) (x : EvM) :
    (api.evRevs (l ++ [x])).length =
      (api.evRevs l).length + (if x.kv.modRev ∈ l.map (fun ev => ev.kv.modRev) then 0 else 1) := by
  unfold api.evRevs
  rw [List.map_append, List.eraseDups_append, List.length_append]
  by_cases h : x.kv.modRev ∈ l.map (fun ev => ev.kv.modRev)
  · rw [ite_eq_left h]
    have h' : ∃ a, a ∈ l ∧ a.kv.modRev = x.kv.modRev := by simpa using h
    simp [List.removeAll, h']
  · rw [ite_eq_right h]
    have h' : ¬ ∃ a, a ∈ l ∧ a.kv.modRev = x.kv.modRev := by simpa using h
    simp [List.removeAll, h', List.eraseDups_cons]

/-- What `ebAdd`'s fold keeps of a batch's revisions (the events `P` added so far): its distinct revisions
at most its count `revs` and at most `watchBatchMax`, its count between `0` and `1001`, its events among
`P`. -/
def ebCap (P : List EvM) (B : EventBatch) : Prop :=
  ((api.evRevs B.evs).length : Int) ≤ sint.Z B.revs ∧ (api.evRevs B.evs).length ≤ api.watchBatchMax ∧
    0 ≤ sint.Z B.revs ∧ sint.Z B.revs ≤ 1001 ∧ ∀ e ∈ B.evs, e ∈ P

theorem ebCap_empty (P : List EvM) : ebCap P .empty := by
  unfold ebCap EventBatch.empty api.evRevs
  simp only [List.map_nil, List.eraseDups_nil, List.length_nil, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨by decide, by unfold api.watchBatchMax; omega, by decide, by decide⟩

/-- **`ebAdd` keeps the cap** of an event at or above every event added before it. -/
theorem ebCap_add (P : List EvM) (x : EvM) (B : EventBatch)
    (hle : ∀ e ∈ P, sint.Z e.kv.modRev ≤ sint.Z x.kv.modRev) (h : ebCap P B) :
    ebCap (P ++ [x]) (ebAdd B x) := by
  obtain ⟨hc, hcm, h0, h1, hP⟩ := h
  have hmax : sint.Z watchBatchMaxRevsV = 1000 := by decide
  have hwm : api.watchBatchMax = 1000 := rfl
  have hP' : ∀ e ∈ B.evs, e ∈ P ++ [x] := fun e he => List.mem_append_left _ (hP e he)
  unfold ebAdd
  by_cases hcap : sint.Z watchBatchMaxRevsV < sint.Z B.revs
  · rw [ite_eq_left hcap]
    exact ⟨hc, hcm, h0, h1, hP'⟩
  · rw [ite_eq_right hcap]
    have hr1 : sint.Z (B.revs + W64 1) = sint.Z B.revs + 1 := by word
    cases hl : B.evs.getLast? with
    | none =>
      show ebCap (P ++ [x]) ⟨[x], W64 1, B.moreRev⟩
      have h1x : (api.evRevs [x]).length = 1 := by
        unfold api.evRevs; simp [List.eraseDups_cons]
      have hw1 : sint.Z (W64 1 : w64) = 1 := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · rw [h1x, hw1]; decide
      · rw [h1x, hwm]; omega
      · rw [hw1]; decide
      · rw [hw1]; decide
      · intro e he'
        simp only [List.mem_singleton] at he'
        subst he'
        exact List.mem_append_right _ (List.mem_singleton_self _)
    | some last =>
      have hlast : last ∈ B.evs := List.mem_of_getLast? hl
      have hlx := hle last (hP last hlast)
      simp only
      by_cases hlt : sint.Z last.kv.modRev < sint.Z x.kv.modRev
      · rw [ite_eq_left hlt]
        by_cases hc2 : sint.Z watchBatchMaxRevsV < sint.Z (B.revs + W64 1)
        · rw [ite_eq_left hc2]
          refine ⟨?_, hcm, ?_, ?_, hP'⟩ <;> dsimp only <;> omega
        · rw [ite_eq_right hc2]
          have hs := evRevs_snoc B.evs x
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
          · split at hs <;> omega
          · split at hs <;> omega
          · omega
          · omega
          · intro e he
            rcases List.mem_append.1 he with he | he
            · exact hP' e he
            · exact List.mem_append_right _ he
      · rw [ite_eq_right hlt]
        have heq : x.kv.modRev = last.kv.modRev := BitVec.eq_of_toInt_eq (by simp only [sint.Z] at hlx hlt ⊢; omega)
        have hmem : x.kv.modRev ∈ B.evs.map (fun ev => ev.kv.modRev) := by
          rw [heq]; exact List.mem_map_of_mem hlast
        have hs := evRevs_snoc B.evs x
        rw [ite_eq_left hmem, Nat.add_zero] at hs
        refine ⟨?_, ?_, h0, h1, ?_⟩ <;> dsimp only
        · rw [hs]; exact hc
        · rw [hs]; exact hcm
        · intro e he
          rcases List.mem_append.1 he with he | he
          · exact hP' e he
          · exact List.mem_append_right _ he

/-- `ebAdd`'s fold over events in revision order, from a batch that has the cap. -/
theorem foldl_ebCap : ∀ (F P : List EvM) (ob : Option EventBatch), RevSorted (P ++ F) →
    ebCap P (ob.getD .empty) →
    ebCap (P ++ F) ((F.foldl (fun ob ev => some (ebAdd (ob.getD .empty) ev)) ob).getD .empty)
  | [], P, ob, _, h => by simpa using h
  | x :: F, P, ob, hs, h => by
    rw [List.foldl_cons]
    have hle : ∀ e ∈ P, sint.Z e.kv.modRev ≤ sint.Z x.kv.modRev := fun e he =>
      (List.pairwise_append.1 hs).2.2 e he x (List.mem_cons_self ..)
    have h' : ebCap (P ++ [x]) ((some (ebAdd (ob.getD .empty) x)).getD .empty) :=
      ebCap_add P x _ hle h
    have hs' : RevSorted ((P ++ [x]) ++ F) := by simpa using hs
    have := foldl_ebCap F (P ++ [x]) _ hs' h'
    simpa using this

/-- **A member's batch of events in revision order spans at most `watchBatchMax` revisions**
(`newWatcherBatch`, `eventBatch.add`'s cap). -/
theorem memberBatch_evRevs_le (r : WatchRange) (st : WatcherSt) (evs : List EvM) (hs : RevSorted evs)
    (B : EventBatch) (h : memberBatch r st evs = some B) : (api.evRevs B.evs).length ≤ api.watchBatchMax := by
  rw [memberBatch_eq] at h
  unfold ebFold at h
  have hs' : RevSorted ([] ++ evs.filter fun ev =>
      r.covers ev.kv.key && decide (sint.Z st.minRev ≤ sint.Z ev.kv.modRev)) := by
    rw [List.nil_append]; exact hs.filter _
  have := foldl_ebCap _ [] none hs' (ebCap_empty [])
  rw [h, Option.getD_some] at this
  exact this.2.1

/-- A member's batch of the log's events (the log shorter than `2^63`, any filter of them: `syncWatchers`'
`rangeEvents` read) spans at most `watchBatchMax` revisions. -/
theorem memberBatch_logEvents_evRevs_le (C : Log) (hlen : C.length < 2 ^ 63) (r : WatchRange) (st : WatcherSt)
    (p : EvM → Bool) (lo hi : Nat) (B : EventBatch)
    (h : memberBatch r st ((logEvents C lo hi).filter p) = some B) :
    (api.evRevs B.evs).length ≤ api.watchBatchMax :=
  memberBatch_evRevs_le r st _ ((logEvents_sorted C hlen lo hi).filter p) B h

end mvcc
end EtcdGrove
end Perennial

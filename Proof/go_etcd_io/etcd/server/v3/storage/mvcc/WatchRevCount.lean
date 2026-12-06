/-
**The events of a log: within a workload, and counted by revisions** (#81, the Watch reply bound's step W2,
2026-12-06; plan `grpc/s14w/WATCH-PLAN.md` §3 (a), (d), §4 W2). Lean-first (no Rocq counterpart). Pure.

- `logEvents_in`: the events of a well-formed log within (`ks`, `vm`) (`LogIn`) have key-values within them: a
  put's is a key-value of the state after it (`applyChanges_in`), a delete's the zero key-value of a key present
  before it (`LogWf'`); and no previous key-value (`logEvents_prevKv`: the server's send loop adds it).
- The counting lemma `evs_length_le`: a sublist of a log's events, at no more than `k` distinct revisions
  (`api.evRevs`), of a log whose revisions have at most `m` changes each (`LogRevsLe`), has at most `k * m`
  events. A revision's events are at most its changes (`evsOfRevM_length_le`), and they are all the log's events
  at their revision (`logEvents_revCount_le`, the log shorter than `2^63`, so revisions do not wrap).

`api.watchBatchMax` and `api.evRevs` are the plan's proposed API vocabulary (§3 (e1), for `ApiState.lean`, spec
text awaiting approval), defined here under the names they would have there, so that they move without renaming.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogRevs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogIn
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

namespace api

/-- `watchBatchMaxRevs` (`watcher_group.go:28`): the most revisions one watch response's events span. -/
@[word_unfold] def watchBatchMax : Nat := 1000

/-- The distinct revisions of events. -/
def evRevs (evs : List EvM) : List w64 := (evs.map fun ev => ev.kv.modRev).eraseDups

theorem mem_evRevs (evs : List EvM) (ev : EvM) (h : ev ∈ evs) : ev.kv.modRev ∈ evRevs evs := by
  unfold evRevs
  rw [List.mem_eraseDups]
  exact List.mem_map_of_mem h

end api

/-! ## The events' key-values -/

theorem evOfKv_key (r : Nat) (kv : EtcdKv) : (evOfKv r kv).kv.key = kv.key := by
  unfold evOfKv; split <;> rfl

theorem evOfKv_value (r : Nat) (kv : EtcdKv) : (evOfKv r kv).kv.value = kv.value := by
  unfold evOfKv; split <;> rfl

theorem evOfKv_prevKv (r : Nat) (kv : EtcdKv) : (evOfKv r kv).prevKv = none := by
  unfold evOfKv; split <;> rfl

/-- **The events of a well-formed log within (`ks`, `vm`) have key-values within them**: a put's is the state's
after it, a delete's is of a key present before it, with an empty value. -/
theorem logEvents_in {ks : List GoString} {vm : Nat} {L : Log} (hin : LogIn ks vm L) (hwf : LogWf' L)
    (lo hi : Nat) : ∀ ev ∈ logEvents L lo hi, KvIn ks vm ev.kv := by
  intro ev hev
  obtain ⟨j, -, -, hev⟩ := (mem_logEvents L lo hi ev).1 hev
  rw [List.getD_eq_getElem?_getD] at hev
  cases hj : L[j]? with
  | none => rw [hj] at hev; simp [evsOfRevM_nil] at hev
  | some cs =>
    rw [hj, Option.getD_some] at hev
    have hcs : ChIn ks vm cs := hin cs (List.mem_of_getElem? hj)
    have hb := stateAt_in hin (j - 1)
    unfold evsOfRevM at hev
    rw [List.mem_filterMap] at hev
    obtain ⟨i, -, hi⟩ := hev
    cases hk : changeKv (W64 j) (stateAt L (j - 1)) cs i with
    | none => rw [hk] at hi; cases hi
    | some kv =>
      rw [hk, Option.map_some, Option.some.injEq] at hi
      subst hi
      have hkv : KvIn ks vm kv := by
        unfold changeKv at hk
        cases hci : cs[i]? with
        | none => rw [hci] at hk; cases hk
        | some c =>
          rw [hci] at hk
          cases c with
          | put k v l =>
            simp only at hk
            have hmem := List.mem_of_find?_eq_some hk
            have htake : ChIn ks vm (cs.take (i + 1)) :=
              fun k' v' l' h => hcs k' v' l' (List.mem_of_mem_take h)
            exact applyChanges_in (W64 j) _ htake _ hb kv hmem
          | del k =>
            simp only [Option.some.injEq] at hk
            subst hk
            have hs := hwf.2 j cs i k hj hci
            obtain ⟨kv', hkv'⟩ := Option.isSome_iff_exists.1 hs
            have hkey := List.find?_some hkv'
            simp only [decide_eq_true_eq] at hkey
            have htake : ChIn ks vm (cs.take i) :=
              fun k' v' l' h => hcs k' v' l' (List.mem_of_mem_take h)
            have hin' := applyChanges_in (W64 j) _ htake _ hb kv' (List.mem_of_find?_eq_some hkv')
            refine ⟨?_, ?_⟩
            · simp only [zeroKv]; rw [← hkey]; exact hin'.1
            · simp [zeroKv]
      unfold KvIn
      rw [evOfKv_key, evOfKv_value]
      exact hkv

/-- **The events of a log carry no previous key-value** (`End` makes none; the server's send loop adds it). -/
theorem logEvents_prevKv (L : Log) (lo hi : Nat) : ∀ ev ∈ logEvents L lo hi, ev.prevKv = none := by
  intro ev hev
  obtain ⟨j, -, -, hev⟩ := (mem_logEvents L lo hi ev).1 hev
  unfold evsOfRevM at hev
  rw [List.mem_filterMap] at hev
  obtain ⟨i, -, hi⟩ := hev
  cases hk : changeKv (W64 j) (stateAt L (j - 1)) (L.getD j []) i with
  | none => rw [hk] at hi; cases hi
  | some kv =>
    rw [hk, Option.map_some, Option.some.injEq] at hi
    subst hi
    exact evOfKv_prevKv j kv

/-! ## Counting events by revisions -/

/-- A revision's events are at most its changes. -/
theorem evsOfRevM_length_le (r : Nat) (b : List EtcdKv) (cs : List Change) :
    (evsOfRevM r b cs).length ≤ cs.length := by
  unfold evsOfRevM
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- A revision of a log whose revisions have at most `m` changes has at most `m`. -/
theorem LogRevsLe.getD {m : Nat} {L : Log} (h : LogRevsLe m L) (j : Nat) : (L.getD j []).length ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : L[j]? with
  | none => simp
  | some cs => exact h cs (List.mem_of_getElem? hj)

/-- **A log's events at one revision `x`** (the log shorter than `2^63`, its revisions at most `m` changes each):
at most `m`. -/
theorem logEvents_revCount_le {m : Nat} {L : Log} (hlen : L.length < 2 ^ 63) (hr : LogRevsLe m L) (lo : Nat)
    (x : w64) : ∀ hi, ((logEvents L lo hi).filter fun ev => decide (ev.kv.modRev = x)).length ≤ m := by
  intro hi
  induction hi with
  | zero => rw [logEvents_empty L (Nat.zero_le lo)]; simp
  | succ h ih =>
    by_cases hlo : h + 1 ≤ lo
    · rw [logEvents_empty L hlo]; simp
    · rw [logEvents_append L (show lo ≤ h by omega) (Nat.le_succ h), logEvents_succ, List.filter_append,
        List.length_append]
      generalize hB : evsOfRevM h (stateAt L (h - 1)) (L.getD h []) = B
      have hBm : (B.filter fun ev => decide (ev.kv.modRev = x)).length ≤ m := by
        rw [← hB]
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (evsOfRevM_length_le _ _ _) (hr.getD h))
      by_cases hne : (B.filter fun ev => decide (ev.kv.modRev = x)) = []
      · rw [hne, List.length_nil]; omega
      · obtain ⟨ev, hev⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filter, decide_eq_true_eq] at hev
        obtain ⟨hevB, hx⟩ := hev
        rw [← hB] at hevB
        obtain ⟨hhL, hmod⟩ := evsOfRevM_getD_rev L h ev hevB
        have hfirst : ((logEvents L lo h).filter fun ev => decide (ev.kv.modRev = x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro ev' hev' hx'
          rw [decide_eq_true_eq] at hx'
          obtain ⟨j, -, hjh, hjL, hmod'⟩ := logEvents_rev L lo h ev' hev'
          have heq : (W64 (j : Int) : w64) = W64 (h : Int) := by rw [← hmod', hx', ← hx]; exact hmod
          have h1 : sint.Z (W64 (j : Int) : w64) = j := by word
          have h2 : sint.Z (W64 (h : Int) : w64) = h := by word
          rw [heq] at h1
          omega
        rw [hfirst, List.length_nil]; omega

/-- Events all at revisions of `R`, at most `m` at each revision: at most `R.length * m`. -/
theorem length_le_of_revs (m : Nat) : ∀ (R : List w64) (s : List EvM), (∀ ev ∈ s, ev.kv.modRev ∈ R) →
    (∀ x, (s.filter fun ev => decide (ev.kv.modRev = x)).length ≤ m) → s.length ≤ R.length * m
  | [], s, hR, _ => by
    cases s with
    | nil => simp
    | cons ev _ => exact absurd (hR ev (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: R, s, hR, hc => by
    have hsplit := List.length_eq_countP_add_countP (fun ev : EvM => decide (ev.kv.modRev = x)) (l := s)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsplit
    have h1 := hc x
    have h2 := length_le_of_revs m R (s.filter fun ev => ¬ decide (ev.kv.modRev = x))
      (by
        intro ev hev
        rw [List.mem_filter] at hev
        obtain ⟨hev, hne⟩ := hev
        rcases List.mem_cons.1 (hR ev hev) with h | h
        · simp [h] at hne
        · exact h)
      (fun y => Nat.le_trans ((List.filter_sublist (l := s)).filter _).length_le (hc y))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The counting lemma**: a sublist of a log's events (the log shorter than `2^63`, its revisions at most `m`
changes each) at no more than `k` distinct revisions has at most `k * m` events. -/
theorem evs_length_le {m k : Nat} {L : Log} (hlen : L.length < 2 ^ 63) (hr : LogRevsLe m L) (lo hi : Nat)
    (s : List EvM) (hs : List.Sublist s (logEvents L lo hi)) (hk : (api.evRevs s).length ≤ k) : s.length ≤ k * m := by
  have h := length_le_of_revs m (api.evRevs s) s (fun ev hev => api.mem_evRevs s ev hev)
    (fun x => Nat.le_trans (hs.filter _).length_le (logEvents_revCount_le hlen hr lo x hi))
  exact Nat.le_trans h (Nat.mul_le_mul_right m hk)

end mvcc
end EtcdGrove
end Perennial

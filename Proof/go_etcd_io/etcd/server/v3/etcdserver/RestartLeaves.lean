/-
(bootstrap restart S1, 2026-11-29, #34's plan) **The restart branch's leaves: their vocabulary.** `bootstrap`'s
`haveWAL` branch (`bootstrap.go`) reads the WAL's valid snapshot records and opens the WAL at the one of the
highest index (`newestSnapshotEntry`), its result a pure function of the records' indexes; with no WAL snapshot it
rebuilds the configuration from the backend's members (`buildConfStateFromV3store`, `membership.learnerOfBk`).
Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- One step of `newestSnapshotEntry`'s loop (`bootstrap.go:494-502`): position `i` replaces the current `idx`
when its index is at least `idx`'s (`s.GetIndex() >= walSnaps[idx].GetIndex()`, unsigned). -/
def newestSnapStep (snaps : List (w64 × w64)) (idx i : Nat) : Nat :=
  if uint.nat (snaps.getD idx (W64 0, W64 0)).1 ≤ uint.nat (snaps.getD i (W64 0, W64 0)).1 then i else idx

/-- **`newestSnapshotEntry`'s result** on the records of indexes and terms `snaps`: the loop over every position,
from `0` (`0` for no record). -/
def newestSnapIdx (snaps : List (w64 × w64)) : Nat :=
  (List.range snaps.length).foldl (newestSnapStep snaps) 0

/-- The loop's value after `k` positions. -/
theorem newestSnap_fold_succ (snaps : List (w64 × w64)) (k : Nat) :
    (List.range (k + 1)).foldl (newestSnapStep snaps) 0 =
      newestSnapStep snaps ((List.range k).foldl (newestSnapStep snaps) 0) k := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The loop's value is a position of maximal index among those it saw** (for at least one position). -/
theorem newestSnap_fold_max (snaps : List (w64 × w64)) (k : Nat) :
    (List.range k).foldl (newestSnapStep snaps) 0 < max k 1 ∧
      ∀ j < k, uint.nat (snaps.getD j (W64 0, W64 0)).1 ≤
        uint.nat (snaps.getD ((List.range k).foldl (newestSnapStep snaps) 0) (W64 0, W64 0)).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newestSnap_fold_succ]
    obtain ⟨hlt, hmax⟩ := ih
    generalize (List.range k).foldl (newestSnapStep snaps) 0 = f at hlt hmax
    unfold newestSnapStep
    split
    · rename_i hle
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Nat.le_trans (hmax j hj) hle
      · exact Nat.le_refl _
    · rename_i hgt
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hmax j hj
      · omega

/-- **`newestSnapshotEntry` picks a record of the highest index**: for at least one record, a position, whose
index no record exceeds. -/
theorem newestSnapIdx_max (snaps : List (w64 × w64)) (h : snaps ≠ []) :
    newestSnapIdx snaps < snaps.length ∧
      ∀ j < snaps.length, uint.nat (snaps.getD j (W64 0, W64 0)).1 ≤
        uint.nat (snaps.getD (newestSnapIdx snaps) (W64 0, W64 0)).1 := by
  have hl : 0 < snaps.length := List.length_pos_iff.2 h
  obtain ⟨h1, h2⟩ := newestSnap_fold_max snaps snaps.length
  exact ⟨by unfold newestSnapIdx; omega, h2⟩

/-- **The learner flag of the member `k`** the backend's read gives at the tracked buckets `bk`
(`membership.membersOfBk`; `false` for no member): how `buildConfStateFromV3store` splits the members' IDs
between voters and learners. -/
def membership.learnerOfBk [GooseExts] (bk : GMap GoString backend.BktData) (k : w64) : Bool :=
  (((membership.membersOfBk bk).1 !! k).map (·.2)).getD false

end EtcdGrove
end Perennial

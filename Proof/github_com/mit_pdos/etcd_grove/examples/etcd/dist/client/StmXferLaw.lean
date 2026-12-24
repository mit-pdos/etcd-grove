/- Lean-first (no Rocq counterpart).

# A committed transfer of the stm workload keeps the accounts (#102 item 13, 2026-12-24)

`stmXferLaw`: `StmModel.lean`'s `StmXferLaw`, from the transfer lemma over any accounts (`concurrency.acctOk_transfer`),
at the four keys `st/0` .. `st/3`, 100 each to start.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StmModel
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTMAccounts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open concurrency internal.strconv

variable [GooseExts]

/-- The accounts' keys. -/
def stmKeys : List GoString := (List.range 4).map stmKeyOf

theorem mem_stmKeys {k : GoString} : k ∈ stmKeys ↔ ∃ i < 4, k = stmKeyOf i := by
  unfold stmKeys
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.1 hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.2 hi, rfl⟩

theorem stmKeys_nodup : stmKeys.Nodup := by
  unfold stmKeys
  refine List.nodup_iff_pairwise_ne.2 (List.pairwise_map.2 ?_)
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 List.nodup_range)
  intro i j hi hj hne h
  exact hne (stmKeyOf_inj (List.mem_range.1 hi) (List.mem_range.1 hj) h)

theorem stmKeys_length : stmKeys.length = 4 := by simp [stmKeys]

theorem stmOk_iff (s : List EtcdKv) : StmOk s ↔ AcctOk stmKeys 100 stmBal s := by
  unfold StmOk AcctOk stmTotal
  rw [stmKeys_length]
  simp only [mem_stmKeys]
  exact Iff.rfl

theorem stmXfer_acct {i j : Nat} {st : STMSt} (h : StmXfer i j st) :
    AcctTransfer stmBal (fun n => fmtInt (W64 n) (W64 10)) (stmKeyOf i) (stmKeyOf j) st := by
  obtain ⟨hi, hj, ei, a, x, h1, h2, h3, h4, h⟩ := h
  refine ⟨ei, a, x, h1, h2, h3, h4, ?_⟩
  by_cases hij : i = j
  · rw [ite_eq_left hij] at h
    refine Or.inl ⟨by rw [hij], fun k => ?_⟩
    rw [h]
    by_cases hk : k = stmKeyOf i
    · rw [ite_eq_left hk, hk]; exact GMap.lookup_insert ..
    · rw [ite_eq_right hk]; exact (GMap.lookup_insert_ne _ _ (Ne.symm hk)).trans (GMap.lookup_empty _)
  · rw [ite_eq_right hij] at h
    obtain ⟨ej, b, h5, h6, h⟩ := h
    have hne : stmKeyOf i ≠ stmKeyOf j := fun he => hij (stmKeyOf_inj hi hj he)
    refine Or.inr ⟨hne, ej, b, h5, h6, fun k => ?_⟩
    rw [h]
    by_cases hkj : k = stmKeyOf j
    · have hki : k ≠ stmKeyOf i := fun he => hne (he.symm.trans hkj)
      rw [ite_eq_right hki, ite_eq_left hkj, hkj]; exact GMap.lookup_insert ..
    · refine (GMap.lookup_insert_ne _ _ (Ne.symm hkj)).trans ?_
      by_cases hki : k = stmKeyOf i
      · rw [ite_eq_left hki, hki]; exact GMap.lookup_insert ..
      · rw [ite_eq_right hki, ite_eq_right hkj]
        exact (GMap.lookup_insert_ne _ _ (Ne.symm hki)).trans (GMap.lookup_empty _)

/-- **A committed transfer keeps the accounts, and adds to the puts the keys it wrote.** -/
theorem stmXferLaw : StmXferLaw := by
  intro i j lvl lo R st s s' ops hl hx hc hs hroom
  have hmem : ∀ {n}, n < 4 → stmKeyOf n ∈ stmKeys := fun hn => mem_stmKeys.2 ⟨_, hn, rfl⟩
  obtain ⟨h1, h2⟩ := acctOk_transfer stmKeys_nodup (init := 100) (rd := stmBal) (by simp [stmBal])
    (fun _ _ h => (stmBal_range h).1)
    (fun n h0 h4 => stmBal_fmt ⟨h0, by rw [stmKeys_length] at h4; omega⟩)
    (hmem hx.1) (hmem hx.2.1) (stmXfer_acct hx) hc hl ((stmOk_iff s).1 hs) hroom
  refine ⟨(stmOk_iff s').2 h1, ?_⟩
  refine Eq.trans h2 ?_
  unfold stmXferPuts
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left (by rw [hij])]; rfl
  · rw [ite_eq_right hij, ite_eq_right fun he => hij (stmKeyOf_inj hx.1 hx.2.1 he)]; rfl

end etcd_dist_client
end EtcdGrove
end Perennial

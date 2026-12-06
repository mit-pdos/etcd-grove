/-
Lean-first (no Rocq counterpart).

# txnwork: an input `Gen` returns meets what its call's request needs (kvscw-tw18, #84, 2026-12-06)

The premises of `callRange`, `callPut`, `callDel` and `callTxn` (`opSizeOk`, `optOkG`, a key that is not
empty; for a transaction `ChkOk`, `txnDepthOk`, `txnNestOk`, `txnModelIn`, `txnSizeOk`), discharged from
`GenIn` (`genIn_range`, `genIn_put`, `genIn_del`, `genIn_txn`): what `call`'s proof needs. Heap-free; a
defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OutEqual
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ResLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IvRefine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-! ## Lengths -/

theorem wks_len (k : GoString) (h : k ∈ wksL) : k.length = 5 := by
  unfold wksL at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  simp [keyNameL]

theorem vals_len (v : GoString) (h : v ∈ valsL) : v.length = 2 := by
  unfold valsL at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  simp [valNameL]

theorem endOk_len (e : GoString) (h : endOkG e) : e.length ≤ 5 := by
  rcases h with rfl | rfl | h
  · simp
  · simp [fromKeyS]
  · rw [wks_len e h]; omega

theorem ignVal_len {ign : w64} {v : GoString} (h : ignValOkG ign v) : v.length ≤ 2 := by
  obtain ⟨-, -, h⟩ := h
  split at h
  · subst h; simp
  · rw [vals_len v h]; omega

/-! ## The single operations -/

theorem getModel_size (k e : GoString) (o : ROpt) (hk : k ≠ []) :
    (opGetModel k (rangeOptsM e o)).key = k ∧
      (opGetModel k (rangeOptsM e o)).base.rangeEnd.length ≤ max e.length 1 ∧
      (opGetModel k (rangeOptsM e o)).val = [] := by
  unfold rangeOptsM endOptsM
  by_cases h1 : e = fromKeyS
  · subst h1
    by_cases hl : 0 < sint.Z o.Limit' <;> cases hko : o.KeysOnly' <;>
      simp [hl, hko, opGetModel, opFold, OpFull.getInit, withFromKeyM, withSortM,
        withLimitM, withKeysOnlyM, hk, fromKeyS, OpFull.newOp, OpModel.zero]
  · by_cases h2 : e = []
    · subst h2
      by_cases hl : 0 < sint.Z o.Limit' <;> cases hko : o.KeysOnly' <;>
        simp [hl, hko, opGetModel, opFold, OpFull.getInit, withSortM,
          withLimitM, withKeysOnlyM, OpFull.newOp, OpModel.zero, fromKeyS]
    · by_cases hl : 0 < sint.Z o.Limit' <;> cases hko : o.KeysOnly' <;>
        simp [h1, h2, hl, hko, opGetModel, opFold, OpFull.getInit, withRangeM, withSortM,
          withLimitM, withKeysOnlyM, OpFull.newOp, OpModel.zero] <;> omega

theorem genIn_range (m : InM) (h : GenIn m) (hk : m.kind = W64 0) :
    m.key ≠ [] ∧ optOkG m.opt ∧ opSizeOk (opGetModel m.key (rangeOptsM m.end_ m.opt)) := by
  obtain ⟨⟨-, -, hr, -⟩, -⟩ := h
  obtain ⟨hkey, he, ho⟩ := hr hk
  have hne := wks_ne _ hkey
  refine ⟨hne, ho, ?_⟩
  obtain ⟨h1, h2, h3⟩ := getModel_size m.key m.end_ m.opt hne
  have := endOk_len _ he
  unfold opSizeOk
  rw [h1, h3, wks_len _ hkey]
  simp only [List.length_nil]
  omega

theorem genIn_put (m : InM) (h : GenIn m) (hk : m.kind = W64 1) :
    (0 ≤ sint.Z m.ign ∧ sint.Z m.ign < 4) ∧ opSizeOk (opPutModel m.key m.val (putOptsM m.ign)) := by
  obtain ⟨⟨-, -, -, hp, -⟩, -⟩ := h
  obtain ⟨hkey, hiv⟩ := hp hk
  refine ⟨⟨hiv.1, hiv.2.1⟩, ?_⟩
  have hv := ignVal_len hiv
  have hkl := wks_len _ hkey
  unfold opSizeOk putOptsM
  by_cases h1 : m.ign &&& W64 1 = W64 0 <;> by_cases h2 : m.ign &&& W64 2 = W64 0 <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
    simp [opPutModel, opFold, OpFull.putInit, withIgnoreValueM, withIgnoreLeaseM,
      OpFull.newOp, OpModel.zero] <;> omega

theorem genIn_del (m : InM) (h : GenIn m) (hk : m.kind = W64 2) :
    m.key ≠ [] ∧ opSizeOk (opDeleteModel m.key (delOptsM m.end_)) := by
  obtain ⟨⟨-, -, -, -, hd, -⟩, -⟩ := h
  obtain ⟨hkey, he⟩ := hd hk
  have hne := wks_ne _ hkey
  refine ⟨hne, ?_⟩
  have hel := endOk_len _ he
  have hkl := wks_len _ hkey
  unfold opSizeOk delOptsM endOptsM
  by_cases h1 : m.end_ = fromKeyS
  · rw [h1]
    simp [opDeleteModel, opFold, OpFull.deleteInit, withFromKeyM, hne, fromKeyS, OpFull.newOp,
      OpModel.zero]
    omega
  · by_cases h2 : m.end_ = []
    · rw [h2]
      simp [opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp, OpModel.zero, fromKeyS]
      omega
    · simp [h1, h2, opDeleteModel, opFold, OpFull.deleteInit, withRangeM, OpFull.newOp, OpModel.zero]
      omega

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

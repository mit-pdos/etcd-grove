/- Lean-first (no Rocq counterpart).

# A transaction through the namespace wrapper, read at the view (etcd-grove#100, 2026-12-19)

The transaction the wrapper sends is the caller's prefixed (`TxnModel.pfx`). Its comparisons hold at a
prefixed store as the caller's do at the store (`cmpHolds_pfx`), so the verdict is the same (`txnOk_pfx`).
(Started by ns100-wl H5; the run's changes and results are next.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsRefine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client

section pure
variable [GooseExts]

theorem cmpKv_pfx (p : GoString) (c : CmpModel) (v : EtcdKv) : cmpKv (c.pfx p) (v.pk p) = cmpKv c v := by
  cases c; rfl

theorem zeroKv_pk (p k : GoString) : zeroKv (p ++ k) = (zeroKv k).pk p := rfl

/-- **A prefixed comparison holds at a prefixed store as the comparison at the store.** -/
theorem cmpHolds_pfx (p : GoString) (hp : PfxGood p) (s : List EtcdKv) (c : CmpModel) :
    cmpHolds (s.map (EtcdKv.pk p)) (c.pfx p) = cmpHolds s c := by
  have hsel : (s.map (EtcdKv.pk p)).filter (fun v => inRange (c.pfx p).key (c.pfx p).rangeEnd v.key) =
      (s.filter (fun v => inRange c.key c.rangeEnd v.key)).map (EtcdKv.pk p) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro v _
    simp only [Function.comp, CmpModel.pfx, EtcdKv.pk_key]
    exact inRange_pfx p hp c.key c.rangeEnd v.key
  unfold cmpHolds
  simp only
  rw [hsel]
  have ht : (c.pfx p).target = c.target := rfl
  by_cases h : s.filter (fun v => inRange c.key c.rangeEnd v.key) = []
  · rw [h, List.map_nil, if_pos rfl, if_pos rfl, ht]
    show (c.target != .value && cmpKv (c.pfx p) (zeroKv (p ++ c.key))) = _
    rw [zeroKv_pk, cmpKv_pfx]
  · have h' : (s.filter (fun v => inRange c.key c.rangeEnd v.key)).map (EtcdKv.pk p) ≠ [] := by
      simpa using h
    rw [if_neg h', if_neg h, List.all_map]
    congr 1

theorem cmpsAll_pfx (p : GoString) (hp : PfxGood p) (s : List EtcdKv) (cs : List CmpModel) :
    (cs.map (CmpModel.pfx p)).all (cmpHolds (s.map (EtcdKv.pk p))) = cs.all (cmpHolds s) := by
  rw [List.all_map]
  congr 1
  funext c
  exact cmpHolds_pfx p hp s c

/-- **A prefixed transaction's verdict at a prefixed store is the transaction's at the store.** -/
theorem txnOk_pfx (p : GoString) (hp : PfxGood p) (s : List EtcdKv) (t : TxnModel) :
    txn.txnOk (s.map (EtcdKv.pk p)) (t.pfx p) = txn.txnOk s t :=
  cmpsAll_pfx p hp s t.cmps

end pure

end etcd_dist
end EtcdGrove
end Perennial

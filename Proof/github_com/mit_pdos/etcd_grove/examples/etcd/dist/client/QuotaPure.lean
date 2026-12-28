/-
Lean-first (no Rocq counterpart).

# The quota workload's requests: their well-formedness and what a prefix `Get` selects (#102 item 16)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaWorkDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist

variable [GooseExts]

/-- `Get(pfx, WithPrefix())`'s request. -/
theorem quGetOp_eq (pfx : GoString) (h : pfx ≠ []) :
    rangeWireOf (opGetModel pfx [withPrefixM]) = rangeOpPlain pfx (prefixRangeEnd pfx) := by
  simp [rangeWireOf, opGetModel, opFold, withPrefixM, OpFull.getInit, OpFull.newOp, OpModel.zero,
    sortOrderWire, sortTargetWire, h, txn.rangeOpOf]

theorem quGet_ok (pfx : GoString) (hl : pfx.length ≤ 100) (h : pfx ≠ []) :
    ¬ opGetPanics [withPrefixM] ∧ (opGetModel pfx [withPrefixM]).t = W64 1 ∧
      (rangeWireOf (opGetModel pfx [withPrefixM])).base.serializable = false ∧
      (opGetModel pfx [withPrefixM]).base.sortSet = false ∧ sortValid (opGetModel pfx [withPrefixM]) = true ∧
      (rangeWireOf (opGetModel pfx [withPrefixM])).base.rev = W64 0 ∧ opSizeOk (opGetModel pfx [withPrefixM]) := by
  refine ⟨durGet_ok.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [opGetModel, opFold, withPrefixM, OpFull.getInit, OpFull.newOp, OpModel.zero, h]
  · rw [quGetOp_eq pfx h]; rfl
  · simp [opGetModel, opFold, withPrefixM, OpFull.getInit, OpFull.newOp, OpModel.zero, h]
  · simp [sortValid, opGetModel, opFold, withPrefixM, OpFull.getInit, OpFull.newOp, OpModel.zero, h]
  · rw [quGetOp_eq pfx h]; rfl
  · exact opSizeOk_opGetModel (K := 100) (E := 100) (V := 0)
      (optsKeep_cons (withPrefixM_keep (by decide) (Nat.le_refl _)) (optsKeep_nil _ _ _)) hl (by decide)

/-- **The key-values of the prefix**, at the current revision. -/
theorem quGet_sel (pfx : GoString) (h : pfx ≠ []) (σ : KVState) (kvs : List EtcdKv) (more : Bool)
    (hs : txn.srvRangeOk (rangeWireOf (opGetModel pfx [withPrefixM]))
      (σ.at (σ.readRev (rangeWireOf (opGetModel pfx [withPrefixM])).base.rev)).kvs kvs more) :
    kvs = quSel pfx σ := by
  rw [quGetOp_eq pfx h] at hs
  rw [(srvRangeOk_plain _ _ _ kvs more hs).1]
  have hrr : σ.readRev (rangeOpPlain pfx (prefixRangeEnd pfx)).base.rev = σ.rev := by
    simp [KVState.readRev, txn.rangeOpOf]
  rw [hrr]
  show σ.kvs.filter _ = _
  apply List.filter_congr
  intro v _
  exact inRange_pfx pfx v.key h

theorem quDel_ok : ¬ opDeletePanics quFill [withPrefixM] ∧ (opDeleteModel quFill [withPrefixM]).t = W64 3 ∧
    opSizeOk (opDeleteModel quFill [withPrefixM]) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · exact durGet_ok.1 h
    · simp [OpFull.deletePanics, opDeleteModel, opFold, withPrefixM, OpFull.deleteInit, OpFull.newOp, OpModel.zero] at h
  · simp [opDeleteModel, opFold, withPrefixM, OpFull.deleteInit, OpFull.newOp, OpModel.zero]
  · exact opSizeOk_opDeleteModel (K := 100) (E := 100) (V := 0)
      (optsKeep_cons (withPrefixM_keep (by decide) (Nat.le_refl _)) (optsKeep_nil _ _ _)) (by decide) (by decide)

end etcd_dist_client
end EtcdGrove
end Perennial

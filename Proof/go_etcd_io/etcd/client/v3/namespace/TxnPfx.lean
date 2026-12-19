/-
Lean-first (no Rocq counterpart).

# The wrapper's transaction builder (#100, 2026-12-19)

`txnPrefix` holds the inner view's builder `t` (its `Txn` field, always the same interface value: the inner
`If`/`Then`/`Else` return it) and the `*kvPrefix`. Its state, for the inner builder's abstract state `B'`, is
`txnPfxB`: the inner builder at the prefixed build (`TxnBuild.pfx`). The pure facts its methods need: a
transaction operation of a prefixed `Op` is the prefixed operation (`txnOpOf_pfx`, `OpT.txnOps_pfxL`), the size
premise of the outer view at `p ++ q` is the inner view's at `p` of the prefixed trees (`OpT.pfxSizeOkL_pfxL`),
and the prefixed builds compose with the appends (`TxnOp.pfxL_app`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Pfx
public import Proof.go_etcd_io.etcd.client.v3.namespace.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI client

theorem TxnOp.pfxL_eq_map (q : GoString) : ∀ ts : List TxnOp, TxnOp.pfxL q ts = ts.map (TxnOp.pfx q)
  | [] => rfl
  | t :: ts => by simp [TxnOp.pfxL, TxnOp.pfxL_eq_map q ts]

theorem TxnOp.pfxL_app (q : GoString) (a b : List TxnOp) :
    TxnOp.pfxL q (a ++ b) = TxnOp.pfxL q a ++ TxnOp.pfxL q b := by
  simp [TxnOp.pfxL_eq_map]

/-- **A prefixed `Op`'s transaction operation is the prefixed operation.** -/
theorem txnOpOf_pfx (q : GoString) (o : OpFull) : txnOpOf (o.pfx q) = (txnOpOf o).map (TxnOp.pfx q) := by
  have h1 : (o.pfx q).t = o.t := rfl
  have h2 : (o.pfx q).base.rev = o.base.rev := rfl
  have h3 : (o.pfx q).ignoreValue = o.ignoreValue := rfl
  have h4 : (o.pfx q).ignoreLease = o.ignoreLease := rfl
  have h5 : (o.pfx q).leaseID = o.leaseID := rfl
  have h6 : (o.pfx q).val = o.val := rfl
  have h7 : (o.pfx q).key = q ++ o.key := rfl
  unfold txnOpOf
  rw [h1, h2, h3, h4, h5, h6, h7]
  repeat' split
  all_goals simp [TxnOp.pfx]

mutual
theorem OpT.txnOp_pfx (q : GoString) : ∀ t : OpT, (t.pfx q).txnOp = t.txnOp.map (TxnOp.pfx q)
  | .leaf o => by simp only [OpT.pfx, OpT.txnOp, txnOpOf_pfx]
  | .txn _ cs ts es => by
    simp only [OpT.pfx, OpT.txnOp, OpT.txnOps_pfxL q ts, OpT.txnOps_pfxL q es]
    cases OpT.txnOps ts <;> cases OpT.txnOps es <;> simp [TxnOp.pfx]
theorem OpT.txnOps_pfxL (q : GoString) :
    ∀ ts : List OpT, OpT.txnOps (OpT.pfxL q ts) = (OpT.txnOps ts).map (TxnOp.pfxL q)
  | [] => by simp [OpT.pfxL, OpT.txnOps, TxnOp.pfxL]
  | t :: ts => by
    simp only [OpT.pfxL, OpT.txnOps, OpT.txnOp_pfx q t, OpT.txnOps_pfxL q ts]
    cases t.txnOp <;> cases OpT.txnOps ts <;> simp [TxnOp.pfxL]
end

mutual
/-- **The outer view's size premise is the inner view's, of the prefixed trees.** -/
theorem OpT.pfxSizeOk_pfx (p q : GoString) : ∀ t : OpT, OpT.pfxSizeOk (p ++ q) t → OpT.pfxSizeOk p (t.pfx q)
  | .leaf o, h => by
    simp only [OpT.pfx, OpT.pfxSizeOk] at h ⊢
    rw [OpFull.pfx_append]; exact h
  | .txn _ cs ts es, h => by
    simp only [OpT.pfx, OpT.pfxSizeOk] at h ⊢
    refine ⟨fun c hc => ?_, OpT.pfxSizeOkL_pfxL p q ts h.2.1, OpT.pfxSizeOkL_pfxL p q es h.2.2⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    rw [CmpModel.pfx_append]; exact h.1 c' hc'
theorem OpT.pfxSizeOkL_pfxL (p q : GoString) :
    ∀ ts : List OpT, OpT.pfxSizeOkL (p ++ q) ts → OpT.pfxSizeOkL p (OpT.pfxL q ts)
  | [], _ => by simp [OpT.pfxL, OpT.pfxSizeOkL]
  | t :: ts, h => by
    simp only [OpT.pfxL, OpT.pfxSizeOkL] at h ⊢
    exact ⟨OpT.pfxSizeOk_pfx p q t h.1, OpT.pfxSizeOkL_pfxL p q ts h.2⟩
end

/-- The bounds `prefixCmps` needs, under the outer prefix `q`, from the view's at `p ++ q`. -/
theorem cmpSizeOk_bounds_of_append (p q : GoString) (c : CmpModel) (h : cmpSizeOk (c.pfx (p ++ q))) :
    q.length + c.key.length < 2 ^ 63 ∧ q.length + c.rangeEnd.length < 2 ^ 63 := by
  have := cmpSizeOk_pfx_bounds (p ++ q) c h
  simp only [List.length_append] at this
  omega

/-- **A build under the prefix `q`**: its model's comparisons and operations prefixed. -/
def TxnBuild.pfx (q : GoString) (b : TxnBuild) : TxnBuild := { b with model := b.model.pfx q }

theorem TxnBuild.pfx_empty (q : GoString) : TxnBuild.empty.pfx q = TxnBuild.empty := by
  simp [TxnBuild.pfx, TxnBuild.empty, TxnModel.pfx, TxnModel.empty, TxnOp.pfxL]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The `*txnPrefix` `tp` at the build `b`**: its `Txn` field the inner builder `t` (owned: `If`/`Then`/`Else`
store into it), its `kv` field the `*kvPrefix` `kv`, and the inner builder's state `B'` at the prefixed build. -/
def txnPfxB (tp : Loc) (t : GoInterfaceOk) (kv : Loc) (q : GoString) (B' : TxnBuild → IProp GF)
    (b : TxnBuild) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.«namespace».txnPrefix go!"Txn" tp ↦ GoInterface.ok t ∗
    structFieldRef go_etcd_io.etcd.client.v3.«namespace».txnPrefix go!"kv" tp ↦□ kv ∗ B' (b.pfx q))

end defs

end EtcdGrove
end Perennial

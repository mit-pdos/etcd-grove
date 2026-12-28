/-
`lkv.Do(ctx, op)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKV

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

/-- What `Do` needs of a nested transaction `op` (`OpTxn(cmps, thenOps, elseOps)`): comparisons
with their operands set, plain operations a transaction can run (fewer than `2^63` in all, for
`Commit`'s `make`), the right to commit it (`commitRight`), and the tokens of the keys they write. -/
def doTxnPre (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (opv : go_etcd_io.etcd.client.v3.Op) (I : IProp GF)
    (Q : w64 → List EtcdKv → IProp GF) : IProp GF :=
  iprop(∃ (ms : List CmpModel) (tos eos : List OpFull) (tops eops : List TxnOp),
    cmpsSetAt opv.cmps' ms ∗ opsAt opv.thenOps' tos ∗ opsAt opv.elseOps' eos ∗
    commitRight lkv γ pfx K F (LTxnBuild.mk ms tos eos true true true) I Q ∗
    ⌜tos.map txnOpOf = tops.map some ∧ eos.map txnOpOf = eops.map some ∧
      (tos.length : Int) + eos.length < 2 ^ 63 ∧ (LTxnBuild.mk ms tos eos true true true).sizeOk pfx ∧
      (LTxnBuild.mk ms tos eos true true true).putsOk ∧ ToksCover γ K (tos ++ eos)⌝)

/-- **`lkv.Do(ctx, op)`**, by the kind of `op` (`o.t`): a get answers as `get` (in the
`OpResponse`'s `get`), a put as `put`, a delete as `delete`, a transaction as `Txn(ctx).If(...)
.Then(...).Else(...).Commit()` (`commitOutcome`); anything else, an empty `OpResponse` and `nil`.
The thread's token is kept (a reader slot borrowed with it from the leasing KV's pool and given
back). A get is one etcd answers
as the model says (`getServed`). A get, put or delete takes `OpShape opKeyMax opKeyMax opValMax`, a transaction `LTxnBuild.sizeOk`
("Leasing's sizes"). The caller has the right to what a
put or delete sends (`keyWrites`, `deleteWrites`); a transaction comes with its `commitRight`. -/
abbrev leasingKV.Do.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (lo : w64) (q : Qp) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (I : IProp GF) (Q : w64 → List EtcdKv → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      opFullAt opv o ∗ etcdReached lo ∗ leasingOpen γ q ∗ threadTok ∗
      ⌜(o.t ≠ W64 4 → OpShape opKeyMax opKeyMax opValMax o) ∧ (o.t = W64 1 → o.getServed)⌝ ∗
      (⌜o.t = W64 2⌝ -∗ ∃ top, ⌜txnOpOf o = some top⌝ ∗ lkvSends lkv (keyWrites pfx o.key top (tokGuard γ K F))) ∗
      (⌜o.t = W64 3⌝ -∗ lkvSends lkv (deleteWrites pfx o (tokGuard γ K F))) ∗
      (⌜o.t = W64 4⌝ -∗ doTxnPre lkv γ pfx K F opv I Q) ∗
      leasingToks γ K F ∗ ⌜(o.t = W64 1 ∨ o.t = W64 2 → o.key ∈ γ.keys → K o.key = true) ∧
        (o.t = W64 3 → ∀ k ∈ γ.keys, inRange o.key o.base.rangeEnd k = true → K k = true)⌝ }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"Do")) (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err);
      leasingOpen γ q ∗ threadTok ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
      (if o.t = W64 1 then
        ∃ v' : Option LeaseVal, ⌜F' = tokSet F o.key v'⌝ ∗ getOutcome γ pfx lo (F o.key) v' o r.get' err
       else
        (if o.t = W64 2 then
          (⌜err ≠ GoInterface.nil ∧ r.put' = null ∧ ToksKept γ K F F'⌝ ∨
           (⌜err = GoInterface.nil⌝ ∗ ∃ top, ⌜txnOpOf o = some top⌝ ∗ putCommitted γ pfx K F F' lo o top r.put'))
        else if o.t = W64 3 then
          (⌜err ≠ GoInterface.nil ∧ r.del' = null ∧ ToksKept γ K F F'⌝ ∨
           (⌜err = GoInterface.nil⌝ ∗ deleteCommitted γ pfx K F F' lo o r.del'))
        else if o.t = W64 4 then
          ∃ (ms : List CmpModel) (tos eos : List OpFull),
            cmpsSetAt opv.cmps' ms ∗ opsAt opv.thenOps' tos ∗ opsAt opv.elseOps' eos ∗
            commitOutcome γ pfx K F F' lo (LTxnBuild.mk ms tos eos true true true) I Q r.txn' err
        else ⌜r = zero_val go_etcd_io.etcd.client.v3.OpResponse ∧ err = GoInterface.nil ∧ F' = F⌝)) }}

end spec

end leasing
end EtcdGrove
end Perennial

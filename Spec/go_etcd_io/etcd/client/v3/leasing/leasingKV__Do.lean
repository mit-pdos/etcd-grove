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
`Commit`'s `make`), and the right to commit it (`commitRight`). -/
def doTxnPre (lkv : Loc) (pfx : GoString) (opv : go_etcd_io.etcd.client.v3.Op) (I : IProp GF)
    (Q : w64 → List EtcdKv → IProp GF) : IProp GF :=
  iprop(∃ (ms : List CmpModel) (tos eos : List OpFull) (tops eops : List TxnOp),
    cmpsSetAt opv.cmps' ms ∗ opsAt opv.thenOps' tos ∗ opsAt opv.elseOps' eos ∗
    commitRight lkv pfx (LTxnBuild.mk ms tos eos true true true) I Q ∗
    ⌜tos.map txnOpOf = tops.map some ∧ eos.map txnOpOf = eops.map some ∧
      (tos.length : Int) + eos.length < 2 ^ 63 ∧ (LTxnBuild.mk ms tos eos true true true).sizeOk pfx ∧
      (LTxnBuild.mk ms tos eos true true true).putsOk⌝)

/-- **`lkv.Do(ctx, op)`**, by the kind of `op` (`o.t`): a get answers as `get` (in the
`OpResponse`'s `get`), a put as `put`, a delete as `delete`, a transaction as `Txn(ctx).If(...)
.Then(...).Else(...).Commit()` (`commitOutcome`); anything else, an empty `OpResponse` and `nil`.
The thread's token is kept (a reader slot borrowed with it from the leasing KV's pool and given
back); the context must be cancelable. A
get, put or delete takes `OpShape opKeyMax opKeyMax opValMax`, a transaction `LTxnBuild.sizeOk`
("Leasing's sizes"). The KV's transactions
are restricted by shape (`leasingTxn`, `InvLeasingShapes.lean`): `γ.adm` admits the put alone, or the
delete (`admitsDelete`); a transaction comes with its `commitRight`. -/
abbrev leasingKV.Do.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (lo : w64) (q : Qp)
    (I : IProp GF) (Q : w64 → List EtcdKv → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs ∗
      opFullAt opv o ∗ etcdReached lo ∗ leasingOpen γ q ∗ threadTok ∗
      ⌜(o.t = W64 2 → ∃ top, txnOpOf o = some top ∧ γ.adm (singleTxn top)) ∧
        (o.t = W64 3 → admitsDelete γ.adm o.key o.base.rangeEnd) ∧
        (o.t ≠ W64 4 → OpShape opKeyMax opKeyMax opValMax o)⌝ ∗
      (⌜o.t = W64 4⌝ -∗ doTxnPre lkv pfx opv I Q) }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"Do")) (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err);
      leasingOpen γ q ∗ threadTok ∗
      (if o.t = W64 1 then getOutcome γ pfx lo o r.get' err
       else
        (if o.t = W64 2 then
          (⌜err ≠ GoInterface.nil ∧ r.put' = null⌝ ∨
           (⌜err = GoInterface.nil⌝ ∗ ∃ top, ⌜txnOpOf o = some top⌝ ∗ putCommitted γ lo o top r.put'))
        else if o.t = W64 3 then
          (⌜err ≠ GoInterface.nil ∧ r.del' = null⌝ ∨
           (⌜err = GoInterface.nil⌝ ∗ deleteCommitted lo o r.del'))
        else if o.t = W64 4 then
          ∃ (ms : List CmpModel) (tos eos : List OpFull),
            cmpsSetAt opv.cmps' ms ∗ opsAt opv.thenOps' tos ∗ opsAt opv.elseOps' eos ∗
            commitOutcome γ lo (LTxnBuild.mk ms tos eos true true true) I Q r.txn' err
        else ⌜r = zero_val go_etcd_io.etcd.client.v3.OpResponse ∧ err = GoInterface.nil⌝)) }}

end spec

end leasing
end EtcdGrove
end Perennial

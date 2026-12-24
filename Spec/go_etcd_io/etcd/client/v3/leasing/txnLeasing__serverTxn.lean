/-
`txn.serverTxn()` (`client/v3/leasing/txn.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`txn.serverTxn()`**: after `waitSession`, locks the written keys' entries, and until it
succeeds commits "if the guards hold (no other client's lease on a written key or range), the
user's transaction nested, else get the written keys' lease keys", revoking the leases found;
on success applies the user's operations to the cache (`commitToCache`) and returns the nested
transaction's response with the outer header: what the client's `Commit` returns for the user's
transaction, and the step of the caller's tokens (`serverOutcome`). The context must be cancelable. The caller
gives the right to commit the transaction (`commitRight`): nothing if anyone may send it
(`commitRight_sends`), a resource if the KV asks for one, which comes back as `Q r s`. -/
abbrev txnLeasing.serverTxn.spec : Prop :=
  ∀ (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (b : LTxnBuild) (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (I : IProp GF) (Q : w64 → List EtcdKv → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (ownTxnLeasing txn lkv γ pfx ctx cs b ∗ lkvReader lkv γ pfx ∗ context.isCancelCtxCtx ctx cs ∗ etcdReached lo ∗
      commitRight lkv γ pfx K F b I Q ∗ ⌜b.sizeOk pfx ∧ b.putsOk⌝) ∗
      leasingToks γ K F ∗ ⌜ToksCover γ K (b.thenOs ++ b.elseOs)⌝ }}
    (App (Val (txn @!! go.GoType.PointerType txnLeasing.ty @!! go!"serverTxn")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (lkvReader lkv γ pfx ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
      ∃ tops eops : List TxnOp, ⌜b.thenOps = some tops ∧ b.elseOps = some eops⌝ ∗
        serverOutcome γ pfx K F F' lo b (b.model tops eops) Q resp err) }}

end spec

end leasing
end EtcdGrove
end Perennial

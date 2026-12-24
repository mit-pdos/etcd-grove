/-
`txn.Commit()` (`client/v3/leasing/txn.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`txn.Commit()`**: the cache's evaluation (`eval`) if it answers, else `serverTxn`:
`commitOutcome`. The context must be cancelable; the thread's token is kept (a reader slot
borrowed with it from the leasing KV's pool and given back). The transaction is within `LTxnBuild.sizeOk`, so
that the server transaction it sends (the user's nested, with guards and fallback gets) fits a gRPC
message ("Leasing's sizes"). The caller has the tokens of the keys its operations write, of those
that have one (`ToksCover`). The caller
gives the right to commit the transaction (`commitRight`): nothing if anyone may send it
(`commitRight_sends`), a resource if the KV asks for one, which comes back as `Q r s`. -/
abbrev txnLeasing.Commit.spec : Prop :=
  ∀ (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (b : LTxnBuild) (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (I : IProp GF) (Q : w64 → List EtcdKv → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ ownTxnLeasing txn lkv γ pfx ctx cs b ∗ threadTok ∗ context.isCancelCtxCtx ctx cs ∗ etcdReached lo ∗
      commitRight lkv γ pfx K F b I Q ∗
      ⌜(b.thenOs.length : Int) + b.elseOs.length < 2 ^ 63 ∧ b.sizeOk pfx ∧ b.putsOk⌝ ∗
      leasingToks γ K F ∗ ⌜ToksCover γ K (b.thenOs ++ b.elseOs)⌝ }}
    (App (Val (txn @!! go.GoType.PointerType txnLeasing.ty @!! go!"Commit")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); threadTok ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
        commitOutcome γ pfx K F F' lo b I Q resp err }}

end spec

end leasing
end EtcdGrove
end Perennial

/-
`lkv.revoke(ctx, key, op)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKV
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__tryModifyOp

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

/-- **`lkv.revoke(ctx, key, op)`**: commits `op` (`top`) guarded by the lease key `pfx ++ key`
created at or before this client's entry revision `rev` (or absent), else puts `"REVOKE"` into
the lease key (keeping its lease) and waits for the holder to give it up (`waitRescind`, no
promise). Returns an error, or (`nil` error) the committed `op` (`opCommitted`), or a response
that did not succeed (`notCommitted`). The context must be cancelable. A caller with `key`'s
token learns that the guard held for its entry (`ToksGuard`); others say nothing (`K` false). The
caller has the right to the transaction it sends (`revokeTxn`), at the guards its token tells. -/
abbrev leasingKV.revoke.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (key : GoString) (opv : go_etcd_io.etcd.client.v3.Op)
    (o : OpFull) (top : TxnOp) (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (isLeasingKV lkv γ pfx ∗ lkvReader lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs ∗
      opFullAt opv o ∗ etcdReached lo ∗
      ⌜txnOpOf o = some top ∧ key.length ≤ opKeyMax ∧ OpShape opKeyMax opKeyMax opValMax o⌝) ∗
      lkvSends lkv (fun t => ∃ g, tokGuard γ K F key g ∧ t = revokeTxn pfx key top g) ∗
      leasingToks γ K F }}
    (App (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"revoke")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opv))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (lkvReader lkv γ pfx ∗ leasingToks γ K F ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
       (⌜err = GoInterface.nil⌝ ∗ (opCommitted lo top (ToksGuard γ pfx K F key) resp ∨ notCommitted resp)))) }}

end spec

end leasing
end EtcdGrove
end Perennial

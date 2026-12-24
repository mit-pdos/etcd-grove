/-
`lkv.put(ctx, op)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.put(ctx, op)`** for a put `op` (`o`, the transaction operation `top`): after
`waitSession`, commits it by `tryModifyOp` or `revoke` (both, if the key is not cached: a finding)
until one succeeds or the context is done; on success updates the key's cache entry under the
lock (`Update`). Returns an error, or the put (`putCommitted`: its revision, the state before it,
and the cache's step). The context must be cancelable. The caller has the
key's token, if the key has one: after an error its entry is as it was or gone (`ToksKept`). The caller has the
right to the transactions the put sends (`keyWrites`), at the guards its token tells (`tokGuard`: `1` if
the token has no entry). -/
abbrev leasingKV.put.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (top : TxnOp) (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (isLeasingKV lkv γ pfx ∗ lkvReader lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs ∗
      opFullAt opv o ∗ etcdReached lo ∗ ⌜o.t = W64 2 ∧ txnOpOf o = some top ∧ OpShape opKeyMax opKeyMax opValMax o⌝) ∗
      lkvSends lkv (keyWrites pfx o.key top (tokGuard γ K F)) ∗
      leasingToks γ K F ∗ ⌜o.key ∈ γ.keys → K o.key = true⌝ }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"put")) (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (pr : Loc) (err : GoInterface), RET (PairV #pr #err); levelTok 0 ∗ (lkvReader lkv γ pfx ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
      (⌜err ≠ GoInterface.nil ∧ pr = null ∧ ToksKept γ K F F'⌝ ∨
       (⌜err = GoInterface.nil⌝ ∗ putCommitted γ pfx K F F' lo o top pr))) }}

end spec

end leasing
end EtcdGrove
end Perennial

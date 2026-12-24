/-
`lkv.delete(ctx, op)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.delete(ctx, op)`** for a delete `op` (`o`): after `waitSession`, a range delete goes to
`deleteRange`; a key's delete is committed by `tryModifyOp` or `revoke` (both, if the key is not
cached: a finding) until one succeeds or the context is done, and deleted from the cache.
Returns an error, or the delete of `o`'s range (`deleteCommitted`). The context must be
cancelable. The caller has the
right to the transactions the delete sends (`deleteWrites`), at the guards its tokens tell (`tokGuard`). -/
abbrev leasingKV.delete.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (isLeasingKV lkv γ pfx ∗ lkvReader lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs ∗
      opFullAt opv o ∗ etcdReached lo ∗ ⌜o.t = W64 3 ∧ OpShape opKeyMax opKeyMax opValMax o⌝) ∗
      lkvSends lkv (deleteWrites pfx o (tokGuard γ K F)) ∗
      leasingToks γ K F ∗ ⌜∀ k ∈ γ.keys, inRange o.key o.base.rangeEnd k = true → K k = true⌝ }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"delete")) (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (dr : Loc) (err : GoInterface), RET (PairV #dr #err); levelTok 0 ∗ (lkvReader lkv γ pfx ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
      (⌜err ≠ GoInterface.nil ∧ dr = null ∧ ToksKept γ K F F'⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ deleteCommitted γ pfx K F F' lo o dr))) }}

end spec

end leasing
end EtcdGrove
end Perennial

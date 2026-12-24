/-
`lkv.deleteRange(ctx, op)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.deleteRange(ctx, op)`** for a range delete `op` (`o`): until the context is done,
revokes the range's lease keys, locks the cached entries in range, and runs `deleteRangeRPC`.
Returns an error, or the delete of `o`'s range (`deleteCommitted`). The context must be
cancelable. The caller has the
right to `deleteRangeRPC`'s transactions (`drpcTxn`), of the range, which is not a single key (its one caller, `delete`, branches on it). -/
abbrev leasingKV.deleteRange.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (isLeasingKV lkv γ pfx ∗ lkvReader lkv γ pfx ∗ sessionReady γ ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      context.isCancelCtxCtx ctx cs ∗ opFullAt opv o ∗ etcdReached lo ∗ ⌜o.base.rangeEnd ≠ [] ∧ OpShape opKeyMax opKeyMax opValMax o⌝) ∗
      lkvSends lkv (fun t => ∃ m, t = drpcTxn pfx o.key o.base.rangeEnd m) ∗
      leasingToks γ K F ∗ ⌜∀ k ∈ γ.keys, inRange o.key o.base.rangeEnd k = true → K k = true⌝ }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"deleteRange")) (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (dr : Loc) (err : GoInterface), RET (PairV #dr #err); levelTok 0 ∗ (lkvReader lkv γ pfx ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
      (⌜err ≠ GoInterface.nil ∧ dr = null ∧ F' = F⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ deleteCommitted γ pfx K F F' lo o dr))) }}

end spec

end leasing
end EtcdGrove
end Perennial

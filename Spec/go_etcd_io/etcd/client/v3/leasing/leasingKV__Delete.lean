/-
`lkv.Delete(ctx, key, opts...)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.Delete(ctx, key, opts...)`**: `delete` of `OpDelete(key, opts...)` (`o := opDeleteModel
key gs`). The context must be cancelable; the thread's token is kept (a reader slot
borrowed with it from the leasing KV's pool and given back). The operation's key and range end are at most `2 ^ 27`
bytes and its value `2 ^ 28` (`OpShape`: leasing's own requests carry it with the prefixed key;
"Leasing's sizes"). The caller has the
right to the transactions the delete sends (`deleteWrites`), at the guards its tokens tell (`tokGuard`). -/
abbrev leasingKV.Delete.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ isLeasingKV lkv γ pfx ∗ threadTok ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs ∗
      optsAt sl gs ∗ etcdReached lo ∗
      lkvSends lkv (deleteWrites pfx (opDeleteModel key gs) (tokGuard γ K F)) ∗ leasingToks γ K F ∗
      ⌜∀ k ∈ γ.keys, inRange (opDeleteModel key gs).key (opDeleteModel key gs).base.rangeEnd k = true →
        K k = true⌝ ∗
      ⌜¬ opDeletePanics key gs ∧ (opDeleteModel key gs).t = W64 3 ∧
        OpShape opKeyMax opKeyMax opValMax (opDeleteModel key gs)⌝ }}
    (App (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"Delete")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #sl))
  {{ (dr : Loc) (err : GoInterface), RET (PairV #dr #err); threadTok ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
      (⌜err ≠ GoInterface.nil ∧ dr = null ∧ ToksKept γ K F F'⌝ ∨
       (⌜err = GoInterface.nil⌝ ∗ deleteCommitted γ pfx K F F' lo (opDeleteModel key gs) dr)) }}

end spec

end leasing
end EtcdGrove
end Perennial

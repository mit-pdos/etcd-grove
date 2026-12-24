/-
`lkv.Get(ctx, key, opts...)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.Get(ctx, key, opts...)`**: `get` of `OpGet(key, opts...)` (`o := opGetModel key gs`), a get etcd answers as
the model says (`getServed`: linearizable, not keys-only). The
operation's key and range end are at most `2 ^ 27` bytes and its value `2 ^ 28` (`OpShape`:
leasing's own requests carry it with the prefixed key; "Leasing's sizes"). -/
abbrev leasingKV.Get.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (lo : w64) (q : Qp) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ optsAt sl gs ∗ etcdReached lo ∗
      ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1 ∧ (opGetModel key gs).getServed ∧
        OpShape opKeyMax opKeyMax opValMax (opGetModel key gs)⌝ ∗ leasingOpen γ q ∗ threadTok ∗
      leasingToks γ K F ∗ ⌜(opGetModel key gs).key ∈ γ.keys → K (opGetModel key gs).key = true⌝ }}
    (App (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"Get")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #sl))
  {{ (ret : Loc) (err : GoInterface), RET (PairV #ret #err); leasingOpen γ q ∗ threadTok ∗
      ∃ v' : Option LeaseVal, leasingToks γ K (tokSet F (opGetModel key gs).key v') ∗
        getOutcome γ pfx lo (F (opGetModel key gs).key) v' (opGetModel key gs) ret err }}

end spec

end leasing
end EtcdGrove
end Perennial

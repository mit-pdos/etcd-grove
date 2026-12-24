/-
`lkv.get(ctx, op)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.get(ctx, op)`** for a get `op` (`o`) that etcd answers as the model says (`getServed`), knowing that etcd reached `lo`, with a fraction
of the "open" token and the thread's token (with which it borrows a reader slot of the leasing KV's
pool; an acquisition hands the slot to the lease monitor it starts): `getOutcome` (the client's
answer, the cache's, an acquisition's, or a failed acquisition's). The caller has the key's token, if the
key has one: a cached answer is the entry its last step left, an acquired one the new entry. -/
abbrev leasingKV.get.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (lo : w64) (q : Qp) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ opFullAt opv o ∗ etcdReached lo ∗
      ⌜o.t = W64 1 ∧ o.getServed ∧ OpShape opKeyMax opKeyMax opValMax o⌝ ∗ leasingOpen γ q ∗ threadTok ∗
      leasingToks γ K F ∗ ⌜o.key ∈ γ.keys → K o.key = true⌝ }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"get")) (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (ret : Loc) (err : GoInterface), RET (PairV #ret #err); leasingOpen γ q ∗ threadTok ∗
      ∃ v' : Option LeaseVal, leasingToks γ K (tokSet F o.key v') ∗
        getOutcome γ pfx lo (F o.key) v' o ret err }}

end spec

end leasing
end EtcdGrove
end Perennial

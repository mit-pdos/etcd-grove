/-
`lkv.deleteRangeRPC(ctx, maxLeaseRev, key, end)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.deleteRangeRPC(ctx, maxLeaseRev, key, end)`**: deletes the range `[key, end)` in a
transaction guarded by every lease key of `[pfx ++ key, pfx ++ end)` created at or before
`maxLeaseRev`, then deletes the deleted keys' entries from the cache. Returns `(nil, err)` on an
error (the range is evicted: `EvictRange`, which evicts `key` alone, a finding), `(nil, nil)` if
the guard failed, or the delete (`deleteCommitted`). The caller has the
right to the transaction it sends (`drpcTxn`).
The range end is not empty: with an empty one the guard would be on the lease keys `[pfx ++ key, pfx)`, which are none, and the
delete unguarded; `deleteRange` never passes one. -/
abbrev leasingKV.deleteRangeRPC.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxLeaseRev : w64) (key e : GoString) (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ etcdReached lo ∗
      ⌜e ≠ [] ∧ key.length ≤ opKeyMax ∧ e.length ≤ opKeyMax⌝) ∗
      lkvSends lkv (fun t => t = drpcTxn pfx key e maxLeaseRev) ∗
      leasingToks γ K F ∗ ⌜∀ k ∈ γ.keys, inRange key e k = true → K k = true⌝ }}
    (App (App (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"deleteRangeRPC")) (Val #(GoInterface.ok ctx))) (Val #maxLeaseRev)) (Val #key)) (Val #e))
  {{ (dr : Loc) (err : GoInterface), RET (PairV #dr #err); levelTok 0 ∗
      ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
      (⌜dr = null ∧ F' = F⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ deleteCommitted γ pfx K F F' lo (rangeDeleteOp key e) dr)) }}

end spec

end leasing
end EtcdGrove
end Perennial

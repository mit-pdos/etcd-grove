/-
`lkv.tryModifyOp(ctx, op)` (`client/v3/leasing/kv.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`lkv.tryModifyOp(ctx, op)`** for a write `op` (`top`) of the key `o.key`: `Lock`s the key's
entry (its revision `rev`, a waiter channel `wc` if cached) and commits `op` guarded by the lease
key's create revision being at most `rev`. Returns `(nil, nil, err)` on an error (the key evicted)
or if the guard failed (`err` nil), or the committed transaction (`opCommitted`) and the waiter
channel to close (nil if the key was not cached: then the caller also runs `revoke`, which
commits `op` **again**, a finding). The key's token (if it has one) keeps its value, unless the key
is not cached: `none` on an error (the entry is evicted) and with no waiter channel. The guard
held for that value (`ToksGuard`). The caller has the right to the transaction it sends
(`modifyTxn`), at the guards its token tells. -/
abbrev leasingKV.tryModifyOp.spec : Prop :=
  ∀ (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (top : TxnOp) (lo : w64) (K : GoString → Bool)
    (F : GoString → Option LeaseVal),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ opFullAt opv o ∗ etcdReached lo ∗
      ⌜txnOpOf o = some top ∧ (o.t = W64 2 ∨ o.t = W64 3) ∧ OpShape opKeyMax opKeyMax opValMax o⌝) ∗
      lkvSends lkv (fun t => ∃ g, tokGuard γ K F o.key g ∧ t = modifyTxn pfx o.key top g) ∗
      leasingToks γ K F ∗ ⌜o.key ∈ γ.keys → K o.key = true⌝ }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"tryModifyOp")) (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (resp : Loc) (wc : GoChan) (err : GoInterface), RET (PairV (PairV #resp #wc) #err); levelTok 0 ∗
      ∃ v : Option LeaseVal, ⌜v = F o.key ∨ v = none⌝ ∗ leasingToks γ K (tokSet F o.key v) ∗
      (⌜resp = null ∧ wc = null ∧ (err ≠ GoInterface.nil → v = none)⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗
        opCommitted lo top (ToksGuard γ pfx K (tokSet F o.key v) o.key) resp ∗
        (⌜wc = null ∧ v = none⌝ ∨ (⌜wc ≠ null⌝ ∗ waitcClose wc)))) }}

end spec

end leasing
end EtcdGrove
end Perennial

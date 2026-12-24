/-
`txn.guardRanges(ops)` (`client/v3/leasing/txn.go`). Lean-first (no Rocq counterpart); see `InvLeasingKV.lean`.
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

/-- **`txn.guardRanges(ops)`**: for each range a non-get operation writes, revokes its lease keys
(`revokeRange`) and gets its last modification, and builds the two comparisons guarding it: an
error (and a nil slice), or comparisons. The context must be cancelable. Every operation on a range that
writes is guarded (`guardsOp`). -/
abbrev txnLeasing.guardRanges.spec : Prop :=
  ∀ (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (dq : DFrac) (sl : GoSlice) (os : List OpFull),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗ levelTok 0 ∗ (structFieldRef txnLeasing go!"lkv" txn ↦{dq} lkv ∗
      structFieldRef txnLeasing go!"ctx" txn ↦{dq} GoInterface.ok ctx ∗ isLeasingKV lkv γ pfx ∗ lkvReader lkv γ pfx ∗
      sessionReady γ ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs ∗ opsAt sl os ∗
      ⌜∀ o ∈ os, o.key.length ≤ opKeyMax ∧ o.base.rangeEnd.length ≤ opKeyMax⌝) }}
    (App (Val (txn @!! go.GoType.PointerType txnLeasing.ty @!! go!"guardRanges")) (Val #sl))
  {{ (cmps : GoSlice) (err : GoInterface), RET (PairV #cmps #err); levelTok 0 ∗ (structFieldRef txnLeasing go!"lkv" txn ↦{dq} lkv ∗
      structFieldRef txnLeasing go!"ctx" txn ↦{dq} GoInterface.ok ctx ∗ lkvReader lkv γ pfx ∗
      (⌜err ≠ GoInterface.nil ∧ cmps = slice.nil⌝ ∨
       (⌜err = GoInterface.nil⌝ ∗ ∃ ms : List CmpModel, cmpsAt cmps ms ∗
        ⌜ms.length ≤ 2 * os.length ∧ (∀ c ∈ ms, guardOf pfx os c.key c.rangeEnd c.val) ∧
          ∀ o ∈ os, o.base.rangeEnd ≠ [] → guardsOp pfx (fun _ _ => True) ms o⌝))) }}

end spec

end leasing
end EtcdGrove
end Perennial

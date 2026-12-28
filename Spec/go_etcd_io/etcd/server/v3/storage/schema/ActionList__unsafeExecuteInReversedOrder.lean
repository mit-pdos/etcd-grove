/-
`ActionList.unsafeExecuteInReversedOrder(lg, tx)` (`actions.go`): runs the actions from the last to the first; a panic if one
fails.
Lean-first (no Rocq counterpart). #102 item 11 stage 2, 2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MigrateDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `as.unsafeExecuteInReversedOrder(lg, tx)`: with `I i` the state before the `i`-th action was done, and the `i`-th action of
`as` taking `I (i + 1)` back to `I i` without an error (`actionUndoes`), it takes the state from `I` of the length back to
`I 0`. That no undo fails is the code's own condition ("Will panic on action error"), so `lg` is not used. -/
abbrev schema.ActionList.unsafeExecuteInReversedOrder.spec : Prop :=
  ∀ (lg : Loc) (tx : GoInterfaceOk) (acl : GoSlice) (dq : DFrac) (acts : List GoInterfaceOk) (I : Nat → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      acl ↦*{dq} acts.map GoInterface.ok ∗ I acts.length ∗
      □ (∀ (i : Nat) (a : GoInterfaceOk), ⌜acts[i]? = some a⌝ -∗ schema.actionUndoes tx a (I (i + 1)) (I i)) }}
    (App (App (Val (acl @!! ActionList.ty @!! go!"unsafeExecuteInReversedOrder")) (Val #lg)) (Val #(GoInterface.ok tx)))
  {{ RET #(); acl ↦*{dq} acts.map GoInterface.ok ∗ I 0 }}

end spec

end EtcdGrove
end Perennial

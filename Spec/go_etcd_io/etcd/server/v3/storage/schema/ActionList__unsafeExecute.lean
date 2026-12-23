/-
`ActionList.unsafeExecute(lg, tx)` (`actions.go`): runs the actions in order; if one fails, undoes the ones before it, from
the last to the first, and returns its error.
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

/-- `as.unsafeExecute(lg, tx)`: all of the actions or none. `I i` is the state after `i` actions. The `i`-th action, from
`I i`, either succeeds, with `I (i + 1)` and a revert action of which `U i` holds, or fails with an error in `Fails`, leaving `I i`; an action that
can fail also shows that the revert actions of the ones before it undo them (`actionUndoes`: the rollback panics on an
error), which an action that cannot fail need not. So the list ends in `I` of its length with no error, or in `I 0` with
the failed action's (in `Fails`: with an empty `Fails` the list cannot fail). -/
abbrev schema.ActionList.unsafeExecute.spec : Prop :=
  ∀ (lg : Loc) (tx : GoInterfaceOk) (acl : GoSlice) (dq : DFrac) (acts : List GoInterfaceOk) (I : Nat → IProp GF)
    (U : Nat → GoInterfaceOk → IProp GF) (Fails : GoInterface → Prop) [∀ i r, Persistent (U i r)],
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      acl ↦*{dq} acts.map GoInterface.ok ∗ I 0 ∗
      □ (∀ (i : Nat) (a : GoInterfaceOk), ⌜acts[i]? = some a⌝ -∗
        schema.actionDoes tx a (I i) (fun rev err => iprop(
          (⌜err = GoInterface.nil⌝ ∗ I (i + 1) ∗ ∃ r, ⌜rev = GoInterface.ok r⌝ ∗ U i r) ∨
          (⌜err ≠ GoInterface.nil ∧ Fails err⌝ ∗ I i ∗
            □ ∀ (j : Nat) (r : GoInterfaceOk), ⌜j < i⌝ -∗ U j r -∗ schema.actionUndoes tx r (I (j + 1)) (I j))))) }}
    (App (App (Val (acl @!! ActionList.ty @!! go!"unsafeExecute")) (Val #lg)) (Val #(GoInterface.ok tx)))
  {{ (err : GoInterface), RET #err; acl ↦*{dq} acts.map GoInterface.ok ∗
      ((⌜err = GoInterface.nil⌝ ∗ I acts.length) ∨ (⌜err ≠ GoInterface.nil ∧ Fails err⌝ ∗ I 0)) }}

end spec

end EtcdGrove
end Perennial

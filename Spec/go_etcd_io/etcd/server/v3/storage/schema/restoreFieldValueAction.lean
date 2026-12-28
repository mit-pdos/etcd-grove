/-
`restoreFieldValueAction(tx, bucket, fieldName)` (`actions.go`): the action that sets the key back to its present value, or
deletes it if it has none.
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

/-- `restoreFieldValueAction(tx, b, k)`: given the caller's triple of `tx.UnsafeRange(b, k, nil, 1)`, from `P` to `M ss` with
`ss` the values, it returns the action that restores them (`restores`: the key set to the one value, or deleted). That
action shares the value's slice with the transaction: it is good as long as the slice is readable, which the caller's
`M` says. -/
abbrev schema.restoreFieldValueAction.spec : Prop :=
  ∀ (tx : GoInterfaceOk) (b : GoInterface) (k : GoSlice) (P : IProp GF) (M : List GoSlice → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ P ∗
      schema.rangeDoes tx b k P M }}
    (App (App (App (Val (@! restoreFieldValueAction)) (Val #(GoInterface.ok tx))) (Val #b)) (Val #k))
  {{ (a : GoInterfaceOk), RET #(GoInterface.ok a); ∃ ss, schema.restores b k ss a ∗ M ss }}

end spec

end EtcdGrove
end Perennial

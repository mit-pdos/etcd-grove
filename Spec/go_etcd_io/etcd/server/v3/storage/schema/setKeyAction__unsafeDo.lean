/-
`setKeyAction.unsafeDo(tx)` (`actions.go`): reads the key, puts the action's value, returns the action that restores what
was read.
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

/-- `a.unsafeDo(tx)`, `a` a `setKeyAction`: given the caller's triples of the read of `a`'s key (`P` to `M ss`, `ss` the
values) and of the put of `a`'s own value there (`M ss` to `Q ss`), it runs both and returns the action that restores
`ss`, and no error. -/
abbrev schema.setKeyAction.unsafeDo.spec : Prop :=
  ∀ (a : setKeyAction) (tx : GoInterfaceOk) (P : IProp GF) (M Q : List GoSlice → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ P ∗
      schema.rangeDoes tx a.Bucket' a.FieldName' P M ∗
      □ (∀ ss, schema.putDoes tx a.Bucket' a.FieldName' a.FieldValue' (M ss) (Q ss)) }}
    (App (Val (a @!! setKeyAction.ty @!! go!"unsafeDo")) (Val #(GoInterface.ok tx)))
  {{ (r : GoInterfaceOk), RET (PairV #(GoInterface.ok r) #(GoInterface.nil)); ∃ ss, schema.restores a.Bucket' a.FieldName' ss r ∗ Q ss }}

end spec

end EtcdGrove
end Perennial

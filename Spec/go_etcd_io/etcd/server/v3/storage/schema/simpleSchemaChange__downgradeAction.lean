/-
`simpleSchemaChange.downgradeAction` (`changes.go`). `c.downgradeAction()`: its `downgrade` field.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.schema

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

/-- `c.downgradeAction()`: the change's `downgrade` action. -/
abbrev schema.simpleSchemaChange.downgradeAction.spec : Prop :=
  ∀ (c : simpleSchemaChange),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema }}
    (App (Val (c @!! simpleSchemaChange.ty @!! go!"downgradeAction")) (Val #()))
  {{ RET #c.downgrade'; True }}

end spec

end EtcdGrove
end Perennial

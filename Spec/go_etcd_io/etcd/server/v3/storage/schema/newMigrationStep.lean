/-
`newMigrationStep(v, isUpgrade, changes)` (`migration.go`): the step to the next (or previous)
minor, its actions the changes' upgrade (or, reversed, downgrade) actions.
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

/-- `newMigrationStep(v, isUpgrade, changes)` of a slice of `simpleSchemaChange`s (`scSlice`): it returns. -/
abbrev schema.newMigrationStep.spec : Prop :=
  ∀ (v : github_com.Masterminds.semver.v3.Version) (isUpgrade : Bool) (changes : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ scSlice changes }}
    (App (App (App (Val (@! newMigrationStep)) (Val #v)) (Val #isUpgrade)) (Val #changes))
  {{ (st : migrationStep), RET #st; True }}

end spec

end EtcdGrove
end Perennial

/-
`newMigrationStep(v, isUpgrade, changes)` (`migration.go`): the step to the next (or previous)
minor, its actions the changes' upgrade (or, reversed, downgrade) actions.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MigrateDefs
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

/-- `newMigrationStep(v, isUpgrade, changes)` of a slice of `schemaChanges`' (`scSlice`): a step (`migStepOk`: its
actions the storage version's) to the next minor of `v` when upgrading, else to the previous one, as `major.minor.0`
(#102 item 11 stage 2, 2026-12-22: until then it only returned). -/
abbrev schema.newMigrationStep.spec : Prop :=
  ∀ (v : github_com.Masterminds.semver.v3.Version) (isUpgrade : Bool) (changes : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ scSlice changes }}
    (App (App (App (Val (@! newMigrationStep)) (Val #v)) (Val #isUpgrade)) (Val #changes))
  {{ (st : migrationStep), RET #st; schema.migStepOk st ∗
      ⌜∃ o, st.target' = go_etcd_io.etcd.api.v3.version.verOf v.major' (if isUpgrade then v.minor' + W64 1 else v.minor' - W64 1) o⌝ }}

end spec

end EtcdGrove
end Perennial

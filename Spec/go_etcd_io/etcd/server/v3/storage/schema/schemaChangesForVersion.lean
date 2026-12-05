/-
`schemaChangesForVersion(v, isUpgrade)` (`schema.go`): `schemaChanges`' entry of `v` (of the next minor
when upgrading), or an error.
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

/-- `schemaChangesForVersion(v, isUpgrade)`: a slice of `schemaChanges`' (`scSlice`: of `simpleSchemaChange`s) or
`nil`, and an error or `nil`. -/
abbrev schema.schemaChangesForVersion.spec : Prop :=
  ∀ (v : github_com.Masterminds.semver.v3.Version) (isUpgrade : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema }}
    (App (App (Val (@! schemaChangesForVersion)) (Val #v)) (Val #isUpgrade))
  {{ (cs : GoSlice) (err : GoInterface), RET (PairV #cs #err); scSlice cs }}

end spec

end EtcdGrove
end Perennial

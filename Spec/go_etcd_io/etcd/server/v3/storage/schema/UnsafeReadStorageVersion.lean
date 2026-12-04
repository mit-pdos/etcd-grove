/-
`UnsafeReadStorageVersion(tx)` (`version.go`): the `Meta` bucket's `storageVersion` value parsed by
`semver.NewVersion`, or `nil` (absent, or it does not parse). The reusable read of the storage version
(b1-schema, 2026-12-04; for `schema.Validate`, and `DetectSchemaVersion`'s, the `/version` handler's, #85).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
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

/-- `UnsafeReadStorageVersion(r)` of a reader whose raw read of the `storageVersion` key holds the token
`Tok` (`svRangeSpec`, what `metaReadTx`'s `RLock` gives): `nil` or a version, read-only; the token back. -/
abbrev schema.UnsafeReadStorageVersion.spec : Prop :=
  ∀ (r : GoInterfaceOk) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ □ svRangeSpec r Tok ∗ Tok }}
    (App (Val (@! UnsafeReadStorageVersion)) (Val #(GoInterface.ok r)))
  {{ (v : Loc), RET #v; Tok ∗ (⌜v = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}

end spec

end EtcdGrove
end Perennial

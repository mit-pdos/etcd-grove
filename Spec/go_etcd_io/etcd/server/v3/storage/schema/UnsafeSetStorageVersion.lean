/-
`UnsafeSetStorageVersion(tx, v)` (`version.go`): puts `v`'s `major.minor.0`, printed, at the storage version's key.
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

/-- `UnsafeSetStorageVersion(tx, v)`: one `tx.UnsafePut(Meta, storageVersion, s)`, `s` the `String()` of `v`'s `major.minor.0`
(`svPutSpec` at that one value), holding the caller's `Tok`; `v` is read. -/
abbrev schema.UnsafeSetStorageVersion.spec : Prop :=
  ∀ (tx : GoInterfaceOk) (v : Loc) (dq : DFrac) (x : github_com.Masterminds.semver.v3.Version) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ v ↦{dq} x ∗ Tok ∗
      schema.svPutSpec tx (· = semver.render (go_etcd_io.etcd.api.v3.version.verOf x.major' x.minor' go!"")) Tok }}
    (App (App (Val (@! UnsafeSetStorageVersion)) (Val #(GoInterface.ok tx))) (Val #v))
  {{ RET #(); v ↦{dq} x ∗ Tok }}

end spec

end EtcdGrove
end Perennial

/-
`s.StorageVersion()` (`server.go:2235-2246`): under `s.bemu`'s read lock, `schema.DetectSchemaVersion`
of the backend's read transaction; `nil` on its error, else a pointer to the detected version.
Stated weakly (#85, 2026-12-04, for the `/version` handler): `nil` or a read-only version, with a
reader slot of `s.bemu` lent and given back. **Not proved**: the schema read is another session's.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. -/
abbrev EtcdServer.StorageVersion.spec : Prop :=
  ∀ (s : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvBemuReader s }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"StorageVersion")) (Val #()))
  {{ (v : Loc), RET #v; srvBemuReader s ∗ (⌜v = null⌝ ∨
      ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}

end spec

end EtcdGrove
end Perennial

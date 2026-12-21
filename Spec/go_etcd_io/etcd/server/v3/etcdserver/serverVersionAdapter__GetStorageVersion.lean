/-
`va.GetStorageVersion()` (`adapters.go:72`): `va.StorageVersion()`, the embedded `*EtcdServer`'s. Lean-first
(d4-status-srv, 2026-12-21: the maintenance server's `Status` reports it).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StorageVersion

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

/-- **`va.GetStorageVersion()`** on a `*serverVersionAdapter` `va` whose embedded server is `s` (read-only):
`EtcdServer.StorageVersion`'s contract at `s`. -/
abbrev serverVersionAdapter.GetStorageVersion.spec : Prop :=
  ∀ (va s lg : Loc) (γbe γlv : GName) (r : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      srvBemuReaderAt s γbe γlv ∗ dghostVar γlv (DFrac.own r) false ∗ levelTok 0 }}
    (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"GetStorageVersion")) (Val #()))
  {{ (v : Loc), RET #v;
      srvBemuReaderAt s γbe γlv ∗ dghostVar γlv (DFrac.own r) false ∗ levelTok 0 ∗
      (⌜v = null⌝ ∨ ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}

end spec

end EtcdGrove
end Perennial

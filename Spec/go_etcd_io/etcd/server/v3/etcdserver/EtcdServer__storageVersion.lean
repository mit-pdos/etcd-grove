/-
`s.storageVersion()` (`server.go`; `StorageVersion`'s and the storage-version monitor's read of the backend): under `s.bemu`'s read lock, `schema.DetectSchemaVersion`
of the backend's read transaction; `nil` on its error (after logging a warning on `s.lg`), else a
pointer to the detected version. Proved (`/version` Stage C) from `srvBemuReaderAt s γbe γlv`, a
share of the server's live flag `dghostVar γlv (DFrac.own r) false` (excluding `Cleanup`'s closed
case in `bemuP`), and `levelTok 0` (to borrow a reader slot from the backend's `rdPool`), all given
back. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SvLend
public import Spec.go_uber_org.zap.Defs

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
abbrev EtcdServer.storageVersion.spec : Prop :=
  ∀ (s lg : Loc) (γbe γlv : GName) (r : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      srvBemuReaderAt s γbe γlv ∗ dghostVar γlv (DFrac.own r) false ∗ levelTok 0 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"storageVersion")) (Val #()))
  {{ (v : Loc), RET #v;
      srvBemuReaderAt s γbe γlv ∗ dghostVar γlv (DFrac.own r) false ∗ levelTok 0 ∗
      (⌜v = null⌝ ∨ ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}

/-- (#102 item 11 stage 2, 2026-12-22) **The same for a caller that lends its reader's token** (`srvBkLend`: the storage version's
monitor, which holds no share of the live flag). -/
abbrev EtcdServer.storageVersion.specLend : Prop :=
  ∀ (s lg : Loc) (γbe γlv : GName) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvBkLend γbe Tok ∗ srvBemuReaderAt s γbe γlv ∗ Tok }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"storageVersion")) (Val #()))
  {{ (v : Loc), RET #v; srvBemuReaderAt s γbe γlv ∗ Tok ∗
      (⌜v = null⌝ ∨ ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}

end spec

end EtcdGrove
end Perennial

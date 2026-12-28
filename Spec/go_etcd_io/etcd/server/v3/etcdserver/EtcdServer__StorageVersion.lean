/-
Spec of `(s *EtcdServer) StorageVersion() *semver.Version` (package `go.etcd.io/etcd/server/v3/etcdserver`,
`server.go`): the storage version a request (`/version`, the peers' downgrade checks) reads from the backend, attached to
the server for it. Lean-first (#102 item 6, 2026-12-27; until 2026-12-22 the unattached read, now `storageVersion`'s spec,
and until 2026-12-27 through an earlier form of the drain).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqRd
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- **`s.StorageVersion()`**, any goroutine, with what it attaches with (`srvAttachRes`: a reader slot of `wgMu`, the right
to read while attached, its level-5 token), a reader slot of `bemu` and its level-0 token (for the backend's read): `nil`
if the server is stopping or the version cannot be told, else the version. Everything comes back. -/
abbrev EtcdServer.StorageVersion.spec : Prop :=
  ∀ (s lg : Loc) (γg : GoNames) (γbe : GName) (γ : mvcc.api.MvccName) (γlv : GName) (nv : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      srvAttachRes s γg γ γlv nv ∗ srvBemuReaderAt s γbe γlv ∗ levelTok 0 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"StorageVersion")) (Val #()))
  {{ (v : Loc), RET #v;
      srvAttachRes s γg γ γlv nv ∗ srvBemuReaderAt s γbe γlv ∗ levelTok 0 ∗
      (⌜v = null⌝ ∨ ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}

end spec

end EtcdGrove
end Perennial

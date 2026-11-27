/-
`version.VersionForPeer(peerVer)` (`api/version/version.go`; etcd-io/etcd#20915, pr-nocrash
2026-11-27). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

/-- **`VersionForPeer(p)`** of a peer's version `p`, `nil` or a version it may read: the version
string to send to that peer, `Version` (`"3.8.0-alpha.0"`, the package's) with its `v` prefix
trimmed when `p` is `nil` or below 3.8: `Version` has none, so it is `Version` either way. -/
abbrev version.VersionForPeer.spec : Prop :=
  ∀ (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version ∗
      (⌜p = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, p ↦□ x) }}
    (App (Val (@! go_etcd_io.etcd.api.v3.version.VersionForPeer)) (Val #p))
  {{ RET #(go!"3.8.0-alpha.0"); True }}

end spec

end EtcdGrove
end Perennial

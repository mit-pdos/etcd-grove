/-
`version.VersionForPeer(peerVer)` (`api/v3/version`; added by etcd-io/etcd#22261, pr-nocrash
2026-11-27): the `X-Server-Version` rafthttp sends a peer. Lean-first.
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

/-- `VersionForPeer(p)` of a nil `p` or one pointing to a version (read-only): `Version` with any
leading `v` stripped for a peer unknown or older than v3.8, `Version` otherwise; `Version` is
`"3.8.0-alpha.0"` (the package's fact), with no `v`, so both are `"3.8.0-alpha.0"`, the string
the callers sent before the PR. -/
abbrev version.VersionForPeer.spec : Prop :=
  ∀ (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version ∗
      (⌜p = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, p ↦□ x) }}
    (App (Val (@! go_etcd_io.etcd.api.v3.version.VersionForPeer)) (Val #p))
  {{ RET #(go!"3.8.0-alpha.0"); True }}

end spec

end EtcdGrove
end Perennial

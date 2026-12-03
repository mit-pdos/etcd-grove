/-
`version.allowedDowngradeVersion(ver)` (`server/etcdserver/version/downgrade.go:57-60`): translated with
its body since 2026-12-03 (recover-proof, `notes/recover-proof.md` R-B4), proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/version/allowedDowngradeVersion.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.github_com.Masterminds.semver.v3.CompareModel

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

/-- **`version.allowedDowngradeVersion(ver)`** of a version `ver` points to (at any fraction, kept)
returns a fresh, read-only version `major.(minor-1).0` of it (Go: `semver.New(ver.Major(),
ver.Minor()-1, 0, "", "")`; the subtraction wraps at minor `0`, as `uint64`'s does). -/
abbrev version.allowedDowngradeVersion.spec : Prop :=
  ∀ (ver : Loc) (dq : DFrac) (x : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ ver ↦{dq} x }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.version.allowedDowngradeVersion)) (Val #ver))
  {{ (r : Loc), RET #r; ⌜r ≠ null⌝ ∗ ver ↦{dq} x ∗ ∃ orig : GoString,
      r ↦□ (github_com.Masterminds.semver.v3.Version.mk x.major' (x.minor' - W64 1) (W64 0) go!"" go!""
        orig) }}

end spec

end EtcdGrove
end Perennial

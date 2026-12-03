/-
`version.MustDetectDowngrade(lg, sv, cv)` (`server/etcdserver/version/downgrade.go:42-55`): translated with
its body since 2026-12-03 (recover-proof, `notes/recover-proof.md` R-B4), proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/version/MustDetectDowngrade.lean`. Lean-first.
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

/-- **The cluster version `xc` is one a server of version `xs` accepts** (`MustDetectDowngrade`'s
check): `xs`'s `major.minor.0` is not below `xc` (`semver.lessThan`, `Version.LessThan`'s model; the
`original` string `semver.New` gives it does not enter the comparison, hence any `o`). -/
def version.svAccepts (xs xc : github_com.Masterminds.semver.v3.Version) : Prop :=
  ∀ o : GoString, ¬ semver.lessThan
    (github_com.Masterminds.semver.v3.Version.mk xs.major' xs.minor' (W64 0) go!"" go!"" o) xc

/-- **`version.MustDetectDowngrade(lg, sv, cv)`** of the server version `sv` (pointing to `xs`, read-only)
and the cluster version `cv`: returns, if `cv` is nil or points (read-only) to a version `xs` accepts
(`svAccepts`). Go: `sv = semver.New(sv.Major(), sv.Minor(), 0, "", "")`, then `lg.Panic` only if `cv !=
nil && sv.LessThan(cv)`, which the premise excludes, so `lg` is not used. -/
abbrev version.MustDetectDowngrade.spec : Prop :=
  ∀ (lg sv cv : Loc) (xs : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ sv ↦□ xs ∗
      (⌜cv = null⌝ ∨ ∃ xc : github_com.Masterminds.semver.v3.Version,
        cv ↦□ xc ∗ ⌜version.svAccepts xs xc⌝) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.version.MustDetectDowngrade))
      (Val #lg)) (Val #sv)) (Val #cv))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

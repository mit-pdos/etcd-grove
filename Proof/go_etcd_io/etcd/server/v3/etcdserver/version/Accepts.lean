/-
**Which cluster versions a server accepts** (`version.MustDetectDowngrade`'s check,
`server/etcdserver/version/downgrade.go:42-55`): `version.svAccepts`, moved here (B7, 2026-12-04,
`notes/axiom-review/semver-parse.md` 3.2, its text unchanged) from `MustDetectDowngrade`'s spec, so that
`apply.semverAtMostServer` (a definition since B7) can name it from a defs module. Lean-first.
-/
module

public import Proof.github_com.Masterminds.semver.v3.CompareModel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

section defs
variable [GooseExts]

/-- **The cluster version `xc` is one a server of version `xs` accepts** (`MustDetectDowngrade`'s
check): `xs`'s `major.minor.0` is not below `xc` (`semver.lessThan`, `Version.LessThan`'s model; the
`original` string `semver.New` gives it does not enter the comparison, hence any `o`). -/
def version.svAccepts (xs xc : github_com.Masterminds.semver.v3.Version) : Prop :=
  ∀ o : GoString, ¬ semver.lessThan
    (github_com.Masterminds.semver.v3.Version.mk xs.major' xs.minor' (W64 0) go!"" go!"" o) xc

end defs

end EtcdGrove
end Perennial

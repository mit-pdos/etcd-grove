/-
`semver.validatePrerelease` (`version.go:743-758`). Lean-first.
-/
module

public import Proof.github_com.Masterminds.semver.v3.PkgInit
public import Proof.github_com.Masterminds.semver.v3.Parse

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
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

/-- `validatePrerelease(p)`: a nil error exactly when `p` is dot-separated non-empty identifiers over
`[0-9A-Za-z-]` (`semver.identsOk`), no numeric one with a leading zero (`semver.preZerosOk`). -/
abbrev semver.validatePrerelease.spec : Prop :=
  ∀ (p : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
    (App (Val (@! github_com.Masterminds.semver.v3.validatePrerelease)) (Val #p))
  {{ (err : GoInterface), RET #err;
      ⌜err = GoInterface.nil ↔ semver.identsOk p = true ∧ semver.preZerosOk p = true⌝ }}

end spec

end EtcdGrove
end Perennial

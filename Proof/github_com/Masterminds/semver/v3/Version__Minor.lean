/-
Proof of `Spec/github_com/Masterminds/semver/v3/Version__Minor.lean` over the real code (`version.go:365-368`;
prove-smalllibs, 2026-11-20: until then a trust-boundary axiom).
-/
module

public import Spec.github_com.Masterminds.semver.v3.Version__Minor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

theorem semver.Version.Minor.wp_proof : semver.Version.Minor.spec (GF := GF) (hG := hG) := by
  intro v
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

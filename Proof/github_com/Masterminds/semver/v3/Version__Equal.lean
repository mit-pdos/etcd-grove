/-
Proof of `Spec/github_com/Masterminds/semver/v3/Version__Equal.lean` over the real code (`version.go`),
over `Compare`'s spec (recover-proof, 2026-12-03).
-/
module

public import Spec.github_com.Masterminds.semver.v3.Version__Equal
public import Spec.github_com.Masterminds.semver.v3.Version__Compare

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

theorem semver.Version.Equal.wp_proof
    (wp_Compare : semver.Version.Compare.spec (GF := GF) (hG := hG)) :
    semver.Version.Equal.spec (GF := GF) (hG := hG) := by
  intro v o dv dw x y
  wp_start as ⟨Hv, Ho⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hv with ⟨Hv, %Hvn⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Ho with ⟨Ho, %Hon⟩
  wp_auto
  wp_if_destruct
  · -- `v == o`
    iapply HΦ
    iframe
    ipureintro; intro h; exact absurd (by assumption) h
  · try rw [decide_eq_false Hon]
    try rw [decide_eq_false Hvn]
    wp_auto
    try rw [decide_eq_false Hon]
    try wp_auto
    wp_apply wp_Compare v o dv dw x y $$ [Hv Ho] as ⟨Hv, Ho⟩
    · iframe
    iapply HΦ
    iframe
    ipureintro; intro _; simp

end proof

end EtcdGrove
end Perennial

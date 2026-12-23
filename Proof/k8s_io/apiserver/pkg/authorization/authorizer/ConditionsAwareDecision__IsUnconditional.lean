/-
The proof of `ConditionsAwareDecision.IsUnconditional.spec` (`Spec/k8s_io/apiserver/pkg/authorizat
ion/authorizer/ConditionsAwareDecision__IsUnconditional.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsUnconditional
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsAllow
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsDeny
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsNoOpinion

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace authorizer

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s_io.apiserver.pkg.authorization.authorizer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apiserver.pkg.authorization.authorizer.Assumptions]

theorem ConditionsAwareDecision.IsUnconditional.wp_proof
    (wp_ConditionsAwareDecision_IsAllow : EtcdGrove.authorizer.ConditionsAwareDecision.IsAllow.spec (GF := GF) (hG := hG))
    (wp_ConditionsAwareDecision_IsDeny : EtcdGrove.authorizer.ConditionsAwareDecision.IsDeny.spec (GF := GF) (hG := hG))
    (wp_ConditionsAwareDecision_IsNoOpinion : EtcdGrove.authorizer.ConditionsAwareDecision.IsNoOpinion.spec (GF := GF) (hG := hG)) :
    ConditionsAwareDecision.IsUnconditional.spec (GF := GF) (hG := hG) := by
  intro d
  wp_start
  wp_auto
  wp_apply (wp_ConditionsAwareDecision_IsAllow d)
  rw [Bool.decide_or, Bool.decide_or]
  cases h11 : decide (d.decisionType' = W64 11)
  · simp only [Bool.false_or]
    wp_auto
    wp_apply (wp_ConditionsAwareDecision_IsDeny d)
    cases h0 : decide (d.decisionType' = W64 0)
    · simp only [Bool.false_or]
      wp_auto
      wp_apply (wp_ConditionsAwareDecision_IsNoOpinion d)
      iapply HΦ
      itrivial
    · simp only [Bool.true_or]
      wp_auto
      iapply HΦ
      itrivial
  · simp only [Bool.true_or]
    wp_auto
    iapply HΦ
    itrivial

end proof

end authorizer
end EtcdGrove
end Perennial

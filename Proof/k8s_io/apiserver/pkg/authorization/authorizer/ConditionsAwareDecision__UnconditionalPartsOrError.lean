/-
The proof of `ConditionsAwareDecision.UnconditionalPartsOrError.spec` (`Spec/k8s_io/apiserver/pkg/
authorization/authorizer/ConditionsAwareDecision__UnconditionalPartsOrError.lean`). Lean-first (no
Rocq counterpart).
-/
module

public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__UnconditionalPartsOrError
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsDeny
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsNoOpinion
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsAllow
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__Reason
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__Error
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__FailureDecision
public import Spec.fmt.ErrorfLeaf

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

theorem ConditionsAwareDecision.UnconditionalPartsOrError.wp_proof
    (wp_ConditionsAwareDecision_IsDeny : EtcdGrove.authorizer.ConditionsAwareDecision.IsDeny.spec (GF := GF) (hG := hG))
    (wp_ConditionsAwareDecision_IsNoOpinion : EtcdGrove.authorizer.ConditionsAwareDecision.IsNoOpinion.spec (GF := GF) (hG := hG))
    (wp_ConditionsAwareDecision_IsAllow : EtcdGrove.authorizer.ConditionsAwareDecision.IsAllow.spec (GF := GF) (hG := hG))
    (wp_ConditionsAwareDecision_Reason : EtcdGrove.authorizer.ConditionsAwareDecision.Reason.spec (GF := GF) (hG := hG))
    (wp_ConditionsAwareDecision_Error : EtcdGrove.authorizer.ConditionsAwareDecision.Error.spec (GF := GF) (hG := hG))
    (wp_ConditionsAwareDecision_FailureDecision : EtcdGrove.authorizer.ConditionsAwareDecision.FailureDecision.spec (GF := GF) (hG := hG))
    (wp_ErrorfLeaf : EtcdGrove.fmt.ErrorfLeaf.spec (GF := GF) (hG := hG)) :
    ConditionsAwareDecision.UnconditionalPartsOrError.spec (GF := GF) (hG := hG) := by
  intro d m
  wp_start as #Hd
  simp only [DecisionDeny, DecisionNoOpinion, DecisionAllow]
  wp_auto
  wp_apply (wp_ConditionsAwareDecision_IsDeny d)
  cases h0 : decide (d.decisionType' = W64 0)
  rotate_left
  · wp_auto
    wp_apply (wp_ConditionsAwareDecision_Reason d)
    wp_apply (wp_ConditionsAwareDecision_Error d)
    iapply HΦ; itrivial
  wp_auto
  wp_apply (wp_ConditionsAwareDecision_IsNoOpinion d)
  cases h12 : decide (d.decisionType' = W64 12)
  rotate_left
  · wp_auto
    wp_apply (wp_ConditionsAwareDecision_Reason d)
    wp_apply (wp_ConditionsAwareDecision_Error d)
    iapply HΦ; itrivial
  wp_auto
  wp_apply (wp_ConditionsAwareDecision_IsAllow d)
  cases h11 : decide (d.decisionType' = W64 11)
  rotate_left
  · wp_auto
    wp_apply (wp_ConditionsAwareDecision_Reason d)
    wp_apply (wp_ConditionsAwareDecision_Error d)
    iapply HΦ; itrivial
  wp_auto
  wp_apply (wp_ConditionsAwareDecision_FailureDecision d m) as -
  · iexact Hd
  wp_apply (wp_ErrorfLeaf _ slice.nil ([] : List GoInterface) (DFrac.own 1)) as %e -
  · isplitr; · iapply ownSlice_nil
    fmt_args_ok
  iapply HΦ; itrivial

end proof

end authorizer
end EtcdGrove
end Perennial

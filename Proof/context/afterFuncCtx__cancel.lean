/-
Proof of `Spec/context/afterFuncCtx__cancel.lean`.
-/
module

public import Spec.context.afterFuncCtx__cancel
public import Perennial.Spec.sync.Once__Do
public import Perennial.Spec.context.cancelCtx__cancel
public import Perennial.Spec.context.removeChild

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode _root_.Perennial.context

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

theorem context.afterFuncCtx.cancel.wp_proof
    (wp_Do : _root_.Perennial.sync.Once.Do.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_cancel : _root_.Perennial.context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_removeChild : _root_.Perennial.context.removeChild.spec (GF := GF) (hG := hG)) :
    context.afterFuncCtx.cancel.spec (GF := GF) (hG := hG) := fun a γ f rm err cause herr => by
  wp_start as ⟨#Ha, #Hce, Hrm⟩
  iunfold context.isAfterFuncCtx at Ha
  icases Ha with ⟨#Hc, #Hf, #Hon⟩
  ihave #Hc' := isCancelCtxOfR_A _ _ _ _ $$ Hc
  wp_auto
  wp_apply wp_cancelCtx_cancel (context.afcC a) γ iprop(True) (CtxErrs.std (fun _ => True)) false err cause herr
    $$ [$Hc'] as -
  · isplitl []
    · rw [CtxErrs.std_err]; iframe Hce
    isplitl []
    · rw [CtxErrs.std_cause]; itrivial
    isplitl []
    · imodintro; itrivial
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  cases rm
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  icases Hrm with ⟨%parent, #Hpf, #Hpar⟩
  wp_auto
  wp_apply wp_removeChild parent
    (interface.mkOk (go.GoType.PointerType context.afterFuncCtx.ty) #a) $$ [$Hpar]
  all_goals
    try wp_auto
    ipersist a
    wp_apply wp_Do (structFieldRef context.afterFuncCtx go!"once" a) (context.afterRun f) iprop(True) _ $$ []
    · isplitl []
      · iexact Hon
      imodintro
      iintro %Φ' HP HΦ'
      wp_auto
      wp_apply wp_fork_tok_upd
      iintro Htt -
      imodintro
      isplitl [HP Htt]
      · iunfold context.afterRun at HP
        (try wp_auto)
        iapply HP $$ Htt
      (try wp_auto)
      iapply HΦ'; itrivial
    try wp_auto
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

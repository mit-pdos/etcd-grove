/-
Proof of `Spec/context/AfterFunc.lean`.
-/
module

public import Spec.context.AfterFunc
public import Spec.context.afterFuncCtx__cancel
public import Proof.sync.OnceLend
public import Perennial.Proof.context.PropagateCancel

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

/-- An `*afterFuncCtx`'s `cancel` is one its parent may call. -/
theorem context.childCancelSpec_afterFuncCtx_of
    (wp_cancel : context.afterFuncCtx.cancel.spec (GF := GF) (hG := hG))
    (a : Loc) (γ : ContextNames) (f : GoFunc) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.isAfterFuncCtx a γ f ⊢
      childCancelSpec iprop(True) (interface.mkOk (go.GoType.PointerType context.afterFuncCtx.ty) #a) := by
  iintro ⟨#Hpkg, #Hc⟩
  simp only [childCancelSpec]
  isplitl []
  · ipureintro; simp
  imodintro
  iintro %err %cause %Φ %herr #Hce - HΦ
  iapply wp_cancel a γ f false err cause herr $$ [$Hpkg $Hc $Hce]
  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  inext; iintro -; iexact HΦ

theorem context.AfterFunc.wp_proof
    (wp_cancel : context.afterFuncCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : _root_.Perennial.context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG)) :
    context.AfterFunc.spec (GF := GF) (hG := hG) := fun parent s f => by
  have wp_propagateCancel_any := wp_propagateCancel_any_of wp_propagateCancel
  wp_start as ⟨#Hctx, Hrun⟩
  ihave #Hctx2 := Hctx
  iunfold isContext at Hctx2
  iunfold isContextDef at Hctx2
  icases Hctx2 with ⟨-, -, -, -, -, -, -, #Hcci, -⟩
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, _, ⟨%canceled, #Hcanceled, %hcanceled⟩, _, _⟩
  ihave #HceC := isCtxErr_of_Canceled _ $$ Hpkg Hcanceled
  wp_auto
  iStructNamedPrefix «$r0» "T"
  ipersist Tf
  imod _root_.Perennial.sync.init_Once (structFieldRef context.afterFuncCtx go!"once" «$r0_ptr»)
    (context.afterRun f) iprop(True) ⊤ $$ [Tonce Hrun] with #Hon
  · iframe Hrun; iexact Tonce
  imod cancelCtx_alloc (context.afcC «$r0_ptr») iprop(True) iprop(True) $$ Hcci TcancelCtx [] with ⟨%γ, #Hc, Hf⟩
  · itrivial
  ihave #Ha : context.isAfterFuncCtx «$r0_ptr» γ f $$ []
  · iunfold context.isAfterFuncCtx; iframe Hc Tf Hon
  ihave #Hk := context.childCancelSpec_afterFuncCtx_of wp_cancel «$r0_ptr» γ f $$ [$Hpkg $Ha]
  (try wp_auto)
  wp_apply +noauto wp_propagateCancel_any (context.afcC «$r0_ptr») parent s _ $$ [$Hf $Hctx $Hk] as Hf
  ipersist Hf
  ipersist a
  wp_auto
  iapply HΦ
  imodintro
  iintro %Φ' HΦ'
  wp_auto
  wp_apply Once.Do.wp_proofLend (structFieldRef context.afterFuncCtx go!"once" «$r0_ptr») (context.afterRun f)
    iprop(True) iprop(∃ b : Bool, stopped_ptr ↦ b) _ $$ [stopped] as ⟨-, ⟨%b, stopped⟩⟩
  · isplitl []
    · iexact Hon
    isplitl [stopped]
    · iexists false; iexact stopped
    imodintro
    iintro %Φ2 ⟨-, ⟨%b0, stopped⟩⟩ HΦ2
    wp_auto
    iapply HΦ2
    isplitl []
    · itrivial
    iexists true; iexact stopped
  cases b
  · wp_auto
    iapply HΦ'
  · wp_auto
    wp_apply wp_cancel «$r0_ptr» γ f true canceled GoInterface.nil hcanceled $$ [$Ha $HceC]
    · simp only [↓reduceIte]
      iexists parent
      iframe Hf
      iapply isParentCtx_ctx parent s; iexact Hctx
    (try wp_auto)
    iapply HΦ'

end proof

end EtcdGrove
end Perennial

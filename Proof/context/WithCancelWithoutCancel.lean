/-
Proof of `Spec/context/WithCancelWithoutCancel.lean`: Perennial's `wp_WithCancel_gen` (whose
`isParentCtx` admits `WithoutCancel(p)`), with `propagateCancel` over a `withoutCancelCtx` parent
proved from the code (its `Done()` is `nil`), and the metadata by Perennial's chain
(`ctxValue_withoutCancel`, `ctxValue_cancel`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.context.WithCancelWithoutCancel
public import Perennial.Proof.context.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- The value `WithoutCancel(inctx)` returns. -/
abbrev wcVal (inctx : GoInterfaceOk) : GoInterfaceOk :=
  _root_.Perennial.context.withoutCancelCtxVal inctx

/-- `c.propagateCancel(withoutCancelCtx{inctx}, c)`: the parent's `Done()` is `nil`, so it only sets
`c`'s parent. -/
theorem wp_propagateCancel_withoutCancel (inctx : GoInterfaceOk) (c : Loc) (γ : context.ContextNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        _root_.Perennial.context.isCancelCtxOfA c γ iprop(True) (fun _ => True) ∗
        _root_.Perennial.context.ctxField c ↦ (interface.nil : GoInterface) ∗ iprop(True) }}
      (App (App (Val (c @!! go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok (wcVal inctx))))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c)))
    {{ RET #(); _root_.Perennial.context.ctxField c ↦ (interface.ok (wcVal inctx) : GoInterface) }} := by
  wp_start as ⟨-, Hf, -⟩
  repeat (first | wp_auto | wp_method_call)
  iapply HΦ $$ Hf

/-- `withoutCancelCtx{inctx}.Deadline()` reports none. -/
theorem deadlineSpec_withoutCancel (inctx : GoInterfaceOk) :
    ⊢ _root_.Perennial.context.deadlineSpec (GF := GF) (wcVal inctx) none := by
  unfold _root_.Perennial.context.deadlineSpec
  simp only [Option.getD]
  imodintro
  iintro %Φ - HΦ
  try wp_method_call
  wp_auto
  iapply HΦ $$ []
  itrivial

theorem context.WithCancelWithoutCancel.wp_proof :
    context.WithCancelWithoutCancel.spec (GF := GF) (hG := hG) := by
  intro inctx md
  iintro %Φ ⟨#Hpkg, #Hmd⟩ HΦ
  ihave #Hcci := _root_.Perennial.context.isClosedchanInit_of_init $$ Hpkg
  iapply _root_.Perennial.context.wp_WithCancel_gen (wcVal inctx) iprop(True) iprop(True)
      (fun c γ => wp_propagateCancel_withoutCancel inctx c γ)
  · iframe #
    isplitl []
    · itrivial
    unfold _root_.Perennial.context.isParentCtx; ileft; ipureintro; exact Or.inr (Or.inr ⟨inctx, rfl⟩)
  inext
  iintro %c %γ %cancel ⟨#Hcancel, #Hc, #Hf⟩
  ihave #Hdl := deadlineSpec_withoutCancel (GF := GF) inctx
  ihave #Hctx : _root_.Perennial.context.isContext
      (interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c)
      { Values := ∅, Deadline := none, Done_gn := γ, PDone := iprop(True) } $$ []
  · iapply _root_.Perennial.context.isContext_cancelCtx c γ iprop(True) (wcVal inctx) _ rfl rfl
    iframe #
  ihave #Hmd' : metadata.outMD
      (interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c) md $$ []
  · iunfold metadata.outMD at Hmd
    icases Hmd with ⟨%v, #Hv, #Hh⟩
    unfold metadata.outMD
    iexists v
    iframe #
    iapply _root_.Perennial.context.ctxValue_cancel c (wcVal inctx) _ _ metadata.mdOutgoingKey_notIntPtr
    iframe #
    iapply _root_.Perennial.context.ctxValue_withoutCancel inctx _ _ metadata.mdOutgoingKey_notIntPtr
    iexact Hv
  ihave #HmdO := metadata.outgoingCtxOkC_of_outMD _ md $$ Hmd'
  iapply HΦ $$ %(interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c)
  iframe #

end proof

end EtcdGrove
end Perennial

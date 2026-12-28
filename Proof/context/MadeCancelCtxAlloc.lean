/-
**A new `*cancelCtx` is a `madeCancelCtx`, whatever errors it will store** (2026-12-28; evidence for
`v3rpc.wp_WithTimeout_weak`'s post, `notes/axiom-review/madecancelctx-definition.md`). Perennial's
`cancelCtx_allocA` at any errors `E` (Perennial's: `isCtxErr`): the step by which `withCancel`'s
`&cancelCtx{}` (go1.27.3 `src/context/context.go:278`) and the `cancelCtx` embedded in
`WithDeadlineCause`'s `&timerCtx{…}` (`:641`) get their lock invariant, the invariant of their `done` and
`err` cells and `isClosedchanInit`. Lean-first.
-/
module

public import Proof.context.MadeCancelCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std Iris.ProofMode

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **The zero `cancelCtx` at `c` becomes a `madeCancelCtx` storing the errors `E`** (any), with Done
proposition `P`, extra lock resource `R` (a `*timerCtx`'s `timerR`) and allowed errors `A`; its `Context`
field is left to `propagateCancel`, which sets it. -/
theorem context.madeCancelCtx_alloc (E : GoInterface → IProp GF) (c : Loc) (P R : IProp GF)
    (A : GoInterface → Prop) :
    ⊢ _root_.Perennial.context.isClosedchanInit -∗
      c ↦ (zero_val _root_.Perennial.context.cancelCtx) -∗ R -∗ |={⊤}=>
      (∃ γ : _root_.Perennial.context.ContextNames,
        (∃ γm, sync.isMutex γm (structFieldRef _root_.Perennial.context.cancelCtx go!"mu" c)
          (context.cancelCtxLockInvE E c γ P R)) ∗
        inv _root_.Perennial.context.cancelCtxN (context.cancelCtxInvE E c γ P A) ∗
        _root_.Perennial.context.isClosedchanInit) ∗
      context.madeCancelCtx c ∗
      _root_.Perennial.context.ctxField c ↦ (interface.nil : GoInterface) := by
  iintro #Hcci Hc HRes
  iStructNamedPrefix Hc "F"
  imod dghostVar_alloc (GF := GF) (none : Option GoChan) with ⟨%gd, Hgd⟩
  icases dghostVar_split _ _ (.own (1 : Qp).half) (.own (1 : Qp).half) $$ [Hgd] with ⟨Hgd1, Hgd2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hgd
  imod dghostVar_alloc (GF := GF) false with ⟨%gc, Hgc⟩
  icases dghostVar_split _ _ (.own (1 : Qp).half) (.own (1 : Qp).half) $$ [Hgc] with ⟨Hgc1, Hgc2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hgc
  imod inv_alloc _root_.Perennial.context.cancelCtxN ⊤ (context.cancelCtxInvE E c ⟨gd, gc⟩ P A)
    $$ [Fdone Ferr Hgd1 Hgc1] with #Hinv
  · inext
    unfold context.cancelCtxInvE
    iexists none, GoInterface.nil
    rw [ite_eq_left rfl]
    dsimp only [_root_.Perennial.context.doneAny]
    iframe Hgd1 Hgc1
    isplitl [Fdone]
    · iapply (sync.atomic.ownValue_zero _ _).1; iexact Fdone
    · iapply (sync.atomic.ownValue_zero _ _).1; iexact Ferr
  ihave HL : context.cancelCtxLockInvE E c ⟨gd, gc⟩ P R $$ [Fchildren Fcause Hgd2 Hgc2 HRes]
  · unfold context.cancelCtxLockInvE
    iexists (zero_val _root_.Perennial.context.cancelCtx).children',
      (zero_val _root_.Perennial.context.cancelCtx).cause', none, false
    simp only [Bool.false_eq_true, ↓reduceIte, named]
    iframe
    ileft; ipureintro; rfl
  imod sync.init_Mutex (context.cancelCtxLockInvE E c ⟨gd, gc⟩ P R) ⊤ _ $$ Fmu HL with #Hmu
  imodintro
  iframe FContext
  isplitl []
  · iexists ⟨gd, gc⟩; iframe #
  unfold context.madeCancelCtx
  iexists E, ⟨gd, gc⟩, P, R, A
  iframe #

end alloc

end EtcdGrove
end Perennial

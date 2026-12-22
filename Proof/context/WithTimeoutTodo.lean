/-
`context.WithTimeout(context.TODO(), d)` (`Spec/context/WithTimeoutTodo.lean`): Perennial's proof of
`wp_WithTimeout_Background_of` (`Perennial/Proof/context/WithDeadlineBackground.lean`) copied with `TODO()` for
`Background()`: `deadlineSpec_todo` for the parent's `Deadline()`, `wp_propagateCancel_todo_any_of` for
`propagateCancel`, `isParentCtx`'s `TODO()` case for `timerCtx.cancel`. A local copy until Perennial has the `TODO()`
case (`notes/perennial-changes.md`, 2026-12-11). Lean-first (m1-adv, 2026-12-11).
-/
module

public import Spec.context.WithTimeoutTodo
public import Perennial.Proof.context.WithDeadlineBackground
public import Perennial.Proof.context.Results

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.context

namespace context

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- `WithDeadlineCause(TODO(), d, cause)` (see the file header). -/
theorem WithDeadlineCause.wp_proofTodoOf
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_Until : time.Until.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Value : context.cancelCtx.Value.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_timerCtx_cancel : context.timerCtx.cancel.spec (GF := GF) (hG := hG))
    (d : time.Time) (cause : GoError) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (App (Val (@! context.WithDeadlineCause)) (Val #(interface.ok todoCtxVal)))
        (Val #d)) (Val #cause))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom todoCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} := by
  have wp_err_Load := wp_err_Load_of wp_VLoad
  have isContext_timerCtx := isContext_timerCtx_of wp_cancelCtx_Done wp_cancelCtx_Err
      wp_cancelCtx_Value wp_VLoad
  have wp_propagateCancel_todo := wp_propagateCancel_todo_any_of wp_propagateCancel
  wp_start
  ihave #Hcci := isClosedchanInit_of_init $$ Hpkg
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, _, ⟨%canceled, #Hcanceled, %hcanceled⟩, ⟨%dexc, #Hdexc, %hdexc⟩, _⟩
  ihave #HceC := isCtxErr_of_Canceled _ $$ Hpkg Hcanceled
  ihave #HceD := isCtxErr_of_DeadlineExceeded _ $$ Hpkg Hdexc
  ihave #HDeadline := deadlineSpec_todo (GF := GF)
  iunfold deadlineSpec at HDeadline
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply HDeadline
  dsimp only [Option.getD]
  (try wp_auto)
  iStructNamedPrefix «$r0» "T"
  ipersist c
  ipersist cause
  ihave HtR : timerR «$r0_ptr» $$ [Ttimer]
  · unfold timerR; iexists _; iframe; ileft; ipureintro; rfl
  imod cancelCtx_alloc (tcc «$r0_ptr») iprop(True) (timerR «$r0_ptr») $$ Hcci TcancelCtx HtR
    with ⟨%γ, #Hc, Hf⟩
  ipersist Tdeadline
  wp_apply wp_propagateCancel_todo (tcc «$r0_ptr») _ $$ [$Hpkg $Hf] as Hf
  ipersist Hf
  ihave #Hc' := isCancelCtxOfR_of _ _ _ _ $$ Hc
  imod machineClockLb_min (L := hG.goose_localGS) with #Hclk0
  wp_apply (wp_Until _) $$ [$Hclk0] as %dur -
  wp_if_destruct
  · wp_apply wp_timerCtx_cancel «$r0_ptr» γ true dexc cause hdexc $$ [$Hc $HceD] as -
    · simp only [↓reduceIte]
      iexists todoCtxVal; iframe #
      unfold isParentCtx; ileft; iapply nilDoneCtx_todo
    iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.timerCtx.ty) #«$r0_ptr») %γ
    isplitl []
    · imodintro
      iintro %Φ' - HΦ'
      wp_auto
      wp_apply wp_timerCtx_cancel «$r0_ptr» γ false canceled GoInterface.nil hcanceled $$ [$Hc $HceC]
        as -
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      iapply HΦ' $$ []; itrivial
    isplitl []
    · iapply isContext_timerCtx «$r0_ptr» γ d _ rfl rfl rfl
      iframe #
    · isplitl []
      · iapply ctxValueFrom_timer «$r0_ptr» todoCtxVal; iexact Hf
      · iapply innerCancelCtx_timer «$r0_ptr» _ iprop(True)
        isplitl []; · iexact Hc'
        imodintro; iintro -; itrivial
  · ihave #Hc2 := Hc
    iunfold isCancelCtxOfR at Hc2
    icases Hc2 with ⟨#Hmu, -, -⟩
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock $$ [$Hmu] as ⟨Hlocked, Hlk⟩
    iunfold cancelCtxLockInv at Hlk
    icases Hlk with ⟨%children, %cause0, %od, %closed, Hchildren, Hcause, Hcl, Hod, HR⟩
    iunfold timerR at HR
    icases HR with ⟨%tm0, Htm0, Htm0r⟩
    wp_apply wp_err_Load (tcc «$r0_ptr») γ iprop(True) false $$ [$Hc'] as %e ⟨-, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    cases e with
    | nil =>
      wp_auto
      wp_apply wp_AfterFunc as %tm #Htm
      · wp_auto
        wp_apply wp_timerCtx_cancel «$r0_ptr» γ true dexc cause hdexc $$ [$Hc $HceD] as -
        · simp only [↓reduceIte]
          iexists todoCtxVal; iframe #
          unfold isParentCtx; ileft; iapply nilDoneCtx_todo
        itrivial
      wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hcl Hod Htm0]
      · inext; unfold cancelCtxLockInv; iexists children, cause0, od, closed; iframe
        unfold timerR; iexists tm; iframe; iright; iexact Htm
      iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.timerCtx.ty) #«$r0_ptr») %γ
      isplitl []
      · imodintro
        iintro %Φ' - HΦ'
        wp_auto
        wp_apply wp_timerCtx_cancel «$r0_ptr» γ true canceled GoInterface.nil hcanceled $$ [$Hc $HceC]
          as -
        · simp only [↓reduceIte]
          iexists todoCtxVal; iframe #
          unfold isParentCtx; ileft; iapply nilDoneCtx_todo
        iapply HΦ' $$ []; itrivial
      isplitl []
      · iapply isContext_timerCtx «$r0_ptr» γ d _ rfl rfl rfl
        iframe #
      · isplitl []
        · iapply ctxValueFrom_timer «$r0_ptr» todoCtxVal; iexact Hf
        · iapply innerCancelCtx_timer «$r0_ptr» _ iprop(True)
          isplitl []; · iexact Hc'
          imodintro; iintro -; itrivial
    | ok ie =>
      wp_auto
      wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hcl Hod Htm0 Htm0r]
      · inext; unfold cancelCtxLockInv; iexists children, cause0, od, closed; iframe
        unfold timerR; iexists tm0; iframe
      iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.timerCtx.ty) #«$r0_ptr») %γ
      isplitl []
      · imodintro
        iintro %Φ' - HΦ'
        wp_auto
        wp_apply wp_timerCtx_cancel «$r0_ptr» γ true canceled GoInterface.nil hcanceled $$ [$Hc $HceC]
          as -
        · simp only [↓reduceIte]
          iexists todoCtxVal; iframe #
          unfold isParentCtx; ileft; iapply nilDoneCtx_todo
        iapply HΦ' $$ []; itrivial
      isplitl []
      · iapply isContext_timerCtx «$r0_ptr» γ d _ rfl rfl rfl
        iframe #
      · isplitl []
        · iapply ctxValueFrom_timer «$r0_ptr» todoCtxVal; iexact Hf
        · iapply innerCancelCtx_timer «$r0_ptr» _ iprop(True)
          isplitl []; · iexact Hc'
          imodintro; iintro -; itrivial

/-- `WithDeadline(TODO(), d)`: `WithDeadlineCause(TODO(), d, nil)`. -/
theorem WithDeadline.wp_proofTodoOf
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_Until : time.Until.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Value : context.cancelCtx.Value.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_timerCtx_cancel : context.timerCtx.cancel.spec (GF := GF) (hG := hG))
    (d : time.Time) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (Val (@! context.WithDeadline)) (Val #(interface.ok todoCtxVal))) (Val #d))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom todoCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} := by
  have wp_WDC := WithDeadlineCause.wp_proofTodoOf wp_Lock wp_Unlock wp_VLoad wp_Until
    wp_AfterFunc wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_Value wp_propagateCancel
    wp_timerCtx_cancel
  wp_start
  wp_auto
  wp_apply (wp_WDC d _) as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx'⟩
  wp_end
  iframe #

/-- `WithTimeout(TODO(), timeout)`: `WithDeadline(TODO(), time.Now().Add(timeout))`,
some deadline `d`. -/
theorem WithTimeout.wp_proofTodoOf
    (wp_TAdd : time.Time.Add.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_Until : time.Until.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Value : context.cancelCtx.Value.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_timerCtx_cancel : context.timerCtx.cancel.spec (GF := GF) (hG := hG))
    (tmo : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (Val (@! context.WithTimeout)) (Val #(interface.ok todoCtxVal)))
        (Val #tmo))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc) (d : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom todoCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} := by
  have wp_WD := WithDeadline.wp_proofTodoOf wp_Lock wp_Unlock wp_VLoad wp_Until
    wp_AfterFunc wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_Value wp_propagateCancel
    wp_timerCtx_cancel
  wp_start
  imod machineClockLb_min (L := hG.goose_localGS) with #Hclk
  wp_auto
  wp_apply (wp_Now _) $$ [$Hclk] as %now -
  wp_apply wp_TAdd as %d -
  wp_apply (wp_WD d) as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx'⟩
  wp_end
  iframe #

end proof

end context

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- `WithTimeout.wp_proofTodoOf` with Perennial's linked results (as `wp_WithTimeout_Background`). -/
theorem context.WithTimeoutTodo.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    context.WithTimeoutTodo.spec (GF := GF) (hG := hG) := by
  intro d
  iintro %Φ #Hpkg HΦ
  wp_apply (context.WithTimeout.wp_proofTodoOf _root_.Perennial.time.Time.wp_Add _root_.Perennial.time.wp_Now
      _root_.Perennial.sync.Mutex.wp_Lock _root_.Perennial.sync.Mutex.wp_Unlock
      _root_.Perennial.sync.atomic.Value.wp_Load _root_.Perennial.time.wp_Until _root_.Perennial.time.wp_AfterFunc
      cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value cancelCtx.wp_propagateCancel
      timerCtx.wp_cancel d) $$ []
    as %ctx' %γ' %cancel %dl ⟨#Hcancel, #Hctx, #Hfrom, -⟩
  iapply HΦ
  iframe #

end link

end EtcdGrove
end Perennial

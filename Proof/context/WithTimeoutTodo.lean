/-
`context.WithTimeout(context.TODO(), d)` (`Spec/context/WithTimeoutTodo.lean`): Perennial's
`context.wp_WithTimeoutX` for a parent that is never done and has no deadline (`deadlineParent_nilDone`), at the
context errors. Lean-first (m1-adv, 2026-12-11).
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

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- `context.WithTimeoutTodo.spec` (see the file header). -/
theorem context.WithTimeoutTodo.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    context.WithTimeoutTodo.spec (GF := GF) (hG := hG) := by
  intro d
  iintro %Φ #Hpkg HΦ
  ihave #Hdl := deadlineSpec_todo (GF := GF)
  ihave #Hnd := nilDoneCtx_todo (GF := GF)
  ihave #Hpar := deadlineParent_nilDone (CtxErrs.std (fun _ => True)) iprop(True)
    (CtxErrs.std (fun _ => True)) _ $$ Hnd Hdl
  ihave #HYC := CtxErrs.stdAll_hasCanceled $$ Hpkg
  ihave #HYD := CtxErrs.stdAll_hasDeadline GoInterface.nil $$ Hpkg
  iapply wp_WithTimeoutX _ _ iprop(True) ∅ todoCtxVal none d $$ [$Hpkg $Hpar $HYC $HYD]
  inext
  iintro %ctx' %c %γ' %cancel %d' ⟨#Hcancel, %hs, #Hf, -, #Hc, -⟩
  iapply HΦ $$ %ctx' %_ %cancel
  isplitl []
  · iexact Hcancel
  isplitl []
  · iapply isContext_isContextX_of _root_.Perennial.sync.atomic.Value.wp_Load
    iframe #
  · iapply ctxValueFrom_deadline ctx' todoCtxVal c hs $$ Hf

end link

end EtcdGrove
end Perennial

/-
Spec of `context.(*afterFuncCtx).cancel`. Lean-first; #102 item 6, 2026-12-27.
-/
module

public import Proof.context.AfterFuncDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode _root_.Perennial.context

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- `a.cancel(rm, err, cause)` for an `*afterFuncCtx` `a` and a typed error `err` that is `Canceled`'s or
`DeadlineExceeded`'s value: cancels the embedded `cancelCtx`, removes `a` from its parent if `rm`, and starts `f` in a
goroutine of its own unless it was started or stopped before. -/
abbrev context.afterFuncCtx.cancel.spec : Prop :=
  ∀ (a : Loc) (γ : ContextNames) (f : GoFunc) (rm : Bool) (err cause : GoInterface),
    isTypedErr err →
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.isAfterFuncCtx a γ f ∗ isCtxErr err ∗
        (if rm then iprop(∃ parent : GoInterfaceOk,
            ctxField (context.afcC a) ↦□ (interface.ok parent : GoInterface) ∗ isParentCtx parent)
         else iprop(True)) }}
      (App (App (App (Val #(methods (go.GoType.PointerType context.afterFuncCtx.ty) go!"cancel" #a))
        (Val #rm)) (Val #err)) (Val #cause))
    {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

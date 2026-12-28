/-
The `*afterFuncCtx` of `context.AfterFunc` (`context.go`): what it shares with its parent and its stop function. A fact
about Perennial's `context` (proposed for it in `notes/perennial-changes.md`). Lean-first; #102 item 6, 2026-12-27.
-/
module

public import Perennial.Proof.context.Base
public import Perennial.Proof.sync.OnceDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode _root_.Perennial.context

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The embedded `cancelCtx` of an `*afterFuncCtx`. -/
abbrev context.afcC (a : Loc) : Loc := structFieldRef context.afterFuncCtx go!"cancelCtx" a

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **`f()` runs in a goroutine of its own**, once: what the caller of `AfterFunc` gives for it. -/
def context.afterRun (f : GoFunc) : IProp GF :=
  iprop(threadTok -∗ WP (App (Val #f) (Val #())) {{ (fun v : val => iprop(⌜v.isPanic = false⌝ ∗ threadTok)) }})

/-- **`a` is a (shared) `*afterFuncCtx`** for `f` (persistent): its `cancelCtx`, and its `once`, which starts `f`. -/
def context.isAfterFuncCtx (a : Loc) (γ : ContextNames) (f : GoFunc) : IProp GF :=
  iprop(isCancelCtxOfR (context.afcC a) γ iprop(True) iprop(True) ∗
    structFieldRef context.afterFuncCtx go!"f" a ↦□ f ∗
    _root_.Perennial.sync.isOnce (structFieldRef context.afterFuncCtx go!"once" a) (context.afterRun f) iprop(True))

instance context.isAfterFuncCtx_persistent (a : Loc) (γ : ContextNames) (f : GoFunc) :
    Persistent (context.isAfterFuncCtx (GF := GF) a γ f) := by
  unfold context.isAfterFuncCtx; infer_instance

/-- An `*afterFuncCtx` as a key of a `children` map is safe (comparable). -/
instance context.safeMapKey_afterFuncCtx (c : Loc) :
    SafeMapKey (GF := GF) context.canceler.ty
      (interface.mkOk (go.GoType.PointerType context.afterFuncCtx.ty) #c : GoInterface) :=
  safeMapKey_interface_pointer _ _ _

end defs

end EtcdGrove
end Perennial

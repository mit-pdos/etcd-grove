/-
Lean-first (no Rocq counterpart).

Eliminations of the untrusted-code predicates of `Defs.lean`, for
`conditionsToAppliedErroredUnevaluated` and `partiallyEvaluateConditionsMapInternal`.
-/
module

public import Proof.k8s_io.apiserver.pkg.authorization.authorizer.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace authorizer

open Iris Iris.BI Iris.ProofMode k8s_io.apiserver.pkg.authorization.authorizer

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apiserver.pkg.authorization.authorizer.Assumptions]

/-! Unfolding the untrusted-code predicates of `Defs.lean` one hypothesis at a time (an `unfold`
would reach every hypothesis and goal mentioning them). -/

theorem isCondition_elim_b2 (c : GoInterface) :
    isCondition (GF := GF) c ⊢ ∃ ci : GoInterfaceOk, ⌜c = .ok ci⌝ ∗
      strMethodOk ci go!"GetID" ∗ strMethodOk ci go!"GetType" ∗
      strMethodOk ci go!"GetCondition" ∗ strMethodOk ci go!"GetDescription" ∗
      (∀ (ctx data : GoInterface), condEvalOk ci ctx data) := by
  unfold isCondition; exact .rfl

theorem strMethodOk_elim_b2 (ci : GoInterfaceOk) (meth : GoString) :
    strMethodOk (GF := GF) ci meth ⊢
      {{ (True : IProp GF) }} (App (Val #(methods ci.ty meth ci.v)) (Val #()))
        {{ (s : GoString), RET #s; True }} := by
  unfold strMethodOk; exact .rfl

theorem evalCondOk_elim_b2 (ev : GoFunc) (cond : GoInterface) :
    evalCondOk (GF := GF) ev ⊢
      {{ isCondition (GF := GF) cond }} (App (Val #ev) (Val #cond))
        {{ (r : ConditionEvaluationResult), RET #r; resOk r }} := by
  unfold evalCondOk evalCondCallOk
  iintro #H
  iexact H

/-- The conditions of the three lists of a conditions map, split. -/
theorem conds_app_b2 (l₁ l₂ : List GoInterface) :
    ([∗list] c ∈ l₁ ++ l₂, isCondition (GF := GF) c) ⊢
      ([∗list] c ∈ l₁, isCondition (GF := GF) c) ∗ ([∗list] c ∈ l₂, isCondition (GF := GF) c) :=
  BigSepL.bigSepL_append.1

/-- The two lists' conditions, joined. -/
theorem conds_app_intro_b2 (l₁ l₂ : List GoInterface) :
    ([∗list] c ∈ l₁, isCondition (GF := GF) c) ∗ ([∗list] c ∈ l₂, isCondition (GF := GF) c) ⊢
      ([∗list] c ∈ l₁ ++ l₂, isCondition (GF := GF) c) :=
  BigSepL.bigSepL_append.2

theorem condEvalOk_elim_b2 (ci : GoInterfaceOk) (ctx data : GoInterface) :
    condEvalOk (GF := GF) ci ctx data ⊢
      {{ (True : IProp GF) }}
        (App (App (Val #(methods ci.ty go!"Evaluate" ci.v)) (Val #ctx)) (Val #data))
        {{ (r : ConditionEvaluationResult), RET #r; resOk r }} := by
  unfold condEvalOk; exact .rfl

theorem maybeEvalCallOk_elim_b2 (f : GoFunc) (ctx cond data : GoInterface) :
    maybeEvalCallOk (GF := GF) f ctx cond data ⊢
      {{ isCondition (GF := GF) cond }}
        (App (App (App (Val #f) (Val #ctx)) (Val #cond)) (Val #data))
        {{ (r : ConditionEvaluationResult), RET #r; resOk r }} := by
  unfold maybeEvalCallOk; exact .rfl

theorem maybeEvalFnOk_elim_b2 (f : GoFunc) :
    maybeEvalFnOk (GF := GF) f ⊢
      ⌜f = func.nil⌝ ∨ ∀ (ctx cond data : GoInterface), maybeEvalCallOk f ctx cond data := by
  unfold maybeEvalFnOk; exact .rfl

theorem evalCallOk_elim_b2 (f : GoFunc) (ctx cond data : GoInterface) :
    evalCallOk (GF := GF) f ctx cond data ⊢
      {{ isCondition (GF := GF) cond }}
        (App (App (App (Val #f) (Val #ctx)) (Val #cond)) (Val #data))
        {{ (b : Bool) (e : GoInterface), RET (PairV #b #e); utilerrors.errTreeOrNil e }} := by
  unfold evalCallOk; exact .rfl

theorem evalFnOk_elim_b2 (f : GoFunc) (ctx cond data : GoInterface) :
    evalFnOk (GF := GF) f ⊢ evalCallOk f ctx cond data := by
  unfold evalFnOk
  iintro #H
  iexact H

/-- Names the value of a points-to (for a closure held in a local variable: its proof gets the
closure as an equation, the rest of the proof an abstract value). -/
theorem pointsto_name_b2 {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) :
    (l ↦ v : IProp GF) ⊢ ∃ w : V, l ↦ w ∗ ⌜w = v⌝ := by
  iintro H
  iexists v
  iframe
  ipureintro; rfl

end wps

end authorizer
end EtcdGrove
end Perennial

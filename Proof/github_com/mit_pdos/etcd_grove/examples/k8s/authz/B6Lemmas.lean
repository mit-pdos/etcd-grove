/-
Lean-first (no Rocq counterpart).

Lemmas of the driver's proofs (`examples/k8s/authz`): the case split of a `rand.Int63n(k)` result.
-/
module

public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__UnconditionalPartsOrFailClosed
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__IsConditionsMap
public import Spec.k8s_io.apiserver.pkg.authorization.authorizer.ConditionsAwareDecision__ConditionsMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_authz

open Iris Iris.BI Iris.ProofMode k8s_io.apiserver.pkg.authorization.authorizer EtcdGrove.authorizer

/-- A result of `rand.Int63n(4)`. -/
theorem int63n_4_cases (x : w64) (h : 0 ≤ sint.Z x ∧ sint.Z x < sint.Z (W64 4)) :
    x = W64 0 ∨ x = W64 1 ∨ x = W64 2 ∨ x = W64 3 := by
  have : sint.Z x = 0 ∨ sint.Z x = 1 ∨ sint.Z x = 2 ∨ sint.Z x = 3 := by
    have h4 : sint.Z (W64 4) = 4 := rfl
    have := h.2; rw [h4] at this; omega
  rcases this with h | h | h | h
  · left; word
  · right; left; word
  · right; right; left; word
  · right; right; right; word

/-- A result of `rand.Int63n(5)`. -/
theorem int63n_5_cases (x : w64) (h : 0 ≤ sint.Z x ∧ sint.Z x < sint.Z (W64 5)) :
    x = W64 0 ∨ x = W64 1 ∨ x = W64 2 ∨ x = W64 3 ∨ x = W64 4 := by
  have : sint.Z x = 0 ∨ sint.Z x = 1 ∨ sint.Z x = 2 ∨ sint.Z x = 3 ∨ sint.Z x = 4 := by
    have h5 : sint.Z (W64 5) = 5 := rfl
    have := h.2; rw [h5] at this; omega
  rcases this with h | h | h | h | h
  · left; word
  · right; left; word
  · right; right; left; word
  · right; right; right; left; word
  · right; right; right; right; word

end k8s_authz
end EtcdGrove
end Perennial

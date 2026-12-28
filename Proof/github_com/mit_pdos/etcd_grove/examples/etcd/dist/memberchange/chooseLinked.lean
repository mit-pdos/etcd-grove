/- The membership writer chooses only transitions enabled in the current slot. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [memberchange.Assumptions]

def membershipStep (id : w64) (learner : Bool) (draw : w64) : w64 :=
  if id = W64 0 then draw % W64 2
  else if learner then draw % W64 3 + W64 2
  else draw % W64 2 + W64 3

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
theorem membershipStep_enabled (id : w64) (learner : Bool) (draw : w64) :
    let k := membershipStep id learner draw
    if id = W64 0 then k = W64 0 ∨ k = W64 1
    else (learner = true ∧ k = W64 2) ∨ k = W64 3 ∨ k = W64 4 := by
  unfold membershipStep
  by_cases h : id = W64 0
  · simp only [h, ↓reduceIte]; word
  cases learner <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> word

theorem choose.wp_proof (id : w64) (learner : Bool) (draw : w64) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! memberchange.choose)) (Val #id)) (Val #learner)) (Val #draw))
    {{ RET #(membershipStep id learner draw); True }} := by
  by_cases h : id = W64 0
  · subst id
    rw [show membershipStep (W64 0) learner draw = draw % W64 2 + W64 0 by simp [membershipStep]]
    iintro %Φ - HΦ
    wp_func_call
    wp_auto
    wp_end
  unfold membershipStep
  rw [ite_eq_right h]
  iintro %Φ - HΦ
  wp_func_call
  wp_auto
  wp_if_destruct
  · contradiction
  cases learner <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wp_auto <;> wp_end

end Perennial.EtcdGrove.etcd_dist
end

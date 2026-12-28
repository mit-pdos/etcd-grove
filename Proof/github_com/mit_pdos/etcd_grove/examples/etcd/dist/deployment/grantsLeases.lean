/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/grantsLeases.lean`. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.grantsLeases

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

theorem grantsLeases.wp_proof :
    etcd_dist.grantsLeases.spec (GF := GF) (hG := hG) := by
  intro k
  by_cases h6 : k = W64 6
  · subst h6
    rw [show kindGrantsLeases (W64 6) = true by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h8 : k = W64 8
  · subst h8
    rw [show kindGrantsLeases (W64 8) = true by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h9 : k = W64 9
  · subst h9
    rw [show kindGrantsLeases (W64 9) = true by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h13 : k = W64 13
  · subst h13
    rw [show kindGrantsLeases (W64 13) = true by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h19 : k = W64 19
  · subst h19
    rw [show kindGrantsLeases (W64 19) = true by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h21 : k = W64 21
  · subst h21
    rw [show kindGrantsLeases (W64 21) = true by decide]
    wp_start
    wp_auto
    wp_end
  rw [show kindGrantsLeases k = false by simp only [kindGrantsLeases, ne_eq, h6, h8, h9, h13, h19, h21, not_false_eq_true, and_self, or_self, decide_true, decide_false]]
  wp_start
  wp_auto
  repeat (simp only [h6, h8, h9, h13, h19, h21, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; try wp_auto)
  wp_end

end proof

end etcd_dist
end EtcdGrove
end Perennial

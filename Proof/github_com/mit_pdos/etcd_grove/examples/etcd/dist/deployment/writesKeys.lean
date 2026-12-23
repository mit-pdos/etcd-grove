/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/writesKeys.lean`. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.writesKeys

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

theorem writesKeys.wp_proof :
    etcd_dist.writesKeys.spec (GF := GF) (hG := hG) := by
  intro k
  by_cases h7 : k = W64 7
  · subst h7
    rw [show kindWritesKeys (W64 7) = false by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h8 : k = W64 8
  · subst h8
    rw [show kindWritesKeys (W64 8) = false by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h9 : k = W64 9
  · subst h9
    rw [show kindWritesKeys (W64 9) = false by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h11 : k = W64 11
  · subst h11
    rw [show kindWritesKeys (W64 11) = false by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h14 : k = W64 14
  · subst h14
    rw [show kindWritesKeys (W64 14) = false by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h17 : k = W64 17
  · subst h17
    rw [show kindWritesKeys (W64 17) = false by decide]
    wp_start
    wp_auto
    wp_end
  by_cases h18 : k = W64 18
  · subst h18
    rw [show kindWritesKeys (W64 18) = false by decide]
    wp_start
    wp_auto
    wp_end
  rw [show kindWritesKeys k = true by simp only [kindWritesKeys, ne_eq, h7, h8, h9, h11, h14, h17, h18, not_false_eq_true, and_self, or_self, decide_true, decide_false]]
  wp_start
  wp_auto
  repeat (simp only [h7, h8, h9, h11, h14, h17, h18, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; try wp_auto)
  wp_end

end proof

end etcd_dist
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

`NodeCount(w)`'s proof (`Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/NodeCount.lean`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeCount

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

theorem NodeCount.wp_proof :
    NodeCount.spec (GF := GF) (hG := hG) := by
  intro w
  wp_start
  wp_auto
  unfold distNodeCount
  by_cases h0 : w.Kind' = W64 0
  · rw [if_pos h0]
    repeat (simp only [h0, decide_true, ↓reduceIte]; try wp_auto)
    wp_end
  by_cases h1 : w.Kind' = W64 1
  · rw [if_neg h0, if_pos h1]
    repeat (simp only [h0, h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; try wp_auto)
    wp_end
  repeat (simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte]; try wp_auto)
  wp_end

end proof

end k8s_dist
end EtcdGrove
end Perennial

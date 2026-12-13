/-
Lean-first (no Rocq counterpart).

The proof of `inRange`: its three cases.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inRange
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem inRange.wp_proof : inRange.spec (GF := GF) (hG := hG) := by
  intro k key e
  wp_start
  wp_auto
  wp_if_destruct
  · rw [show inRangeL k key [] = decide (k = key) by simp [inRangeL]]
    iapply HΦ; itrivial
  · wp_if_destruct
    · rw [show inRangeL k key [0#8] = decide (go.GoStringLe key k) by
        simp [inRangeL, fromKeyS, go.goStringLe_iff_not_lt]]
      iapply HΦ; itrivial
    · wp_if_destruct
      · rw [show inRangeL k key e = decide (go.GoStringLt k e) by
          have h1 : e ≠ fromKeyS := by simpa [fromKeyS] using ‹¬e = [0#8]›
          simp [inRangeL, *, (go.goStringLe_iff_not_lt key k).1 Hif]]
        iapply HΦ; itrivial
      · rw [show inRangeL k key e = false by
          have h1 : e ≠ fromKeyS := by simpa [fromKeyS] using ‹¬e = [0#8]›
          have h2 : go.GoStringLt k key := by
            exact Classical.byContradiction fun h => Hif ((go.goStringLe_iff_not_lt key k).2 h)
          unfold inRangeL
          rw [if_neg ‹¬e = []›, if_neg h1]
          simp [h2]]
        iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

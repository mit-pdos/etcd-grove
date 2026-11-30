/- Lean-first (no Rocq counterpart). The proof of `walSnapDisc.spec`. -/
module

public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.walSnapDisc

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.wal

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.wal.Assumptions]

theorem walSnapDisc.wp_proof : walSnapDisc.spec (GF := GF) (hG := hG) := by
  intro v c d idx
  wp_start as Hc
  iunfold contentsRep at Hc
  icases Hc with ⟨%Hf, -⟩
  obtain ⟨hhs, hbi, -⟩ := Hf
  wp_auto
  wp_if_destruct
  · have h1 : uint.nat idx < uint.nat c.baseIdx := by rw [← hbi]; word
    simp only [tSnapDisc, h1, ↓reduceIte]
    wp_end
  · have h1 : ¬ uint.nat idx < uint.nat c.baseIdx := by rw [← hbi]; intro h; apply Hif; word
    wp_if_destruct
    · have h2 : uint.nat c.hs.commit' < uint.nat idx := by rw [← hhs]; word
      simp only [tSnapDisc, h1, h2, ↓reduceIte, decide_true, Bool.true_or]
      wp_end
    · have h2 : ¬ uint.nat c.hs.commit' < uint.nat idx := by rw [← hhs]; intro h; apply Hif; word
      wp_if_destruct
      · simp only [tSnapDisc, h2, decide_false, Bool.false_or, ← hbi, decide_true, ite_self,
          Bool.true_and]
        wp_end
      · have h3 : ¬ idx = c.baseIdx := by rw [← hbi]; exact Hif
        simp only [tSnapDisc, h1, h2, h3, ↓reduceIte, decide_false, Bool.false_or, Bool.false_and]
        wp_end

end proof

end etcd_wal
end EtcdGrove
end Perennial

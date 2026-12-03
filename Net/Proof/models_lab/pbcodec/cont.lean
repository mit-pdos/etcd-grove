/-
The proof of `Net/Spec/models_lab/pbcodec/cont.lean`.
-/
module

public import Net.Spec.models_lab.pbcodec.cont

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbcodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem cont.wp_proof : cont.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  wp_auto
  have h128 : uint.nat (W8 128) = 128 := rfl
  have h191 : uint.nat (W8 191) = 191 := rfl
  wp_if_destruct
  · (try wp_auto)
    have : utf8Cont c = decide (uint.Z c ≤ uint.Z (W8 191)) := by
      unfold utf8Cont
      have h1 : 0x80 ≤ c.toNat := by word
      apply decide_eq_decide.mpr
      constructor
      · intro h; word
      · intro h; exact ⟨h1, by word⟩
    rw [this]
    iapply HΦ
    iframe
  · have hlt : c.toNat < 128 := by
      have : ¬ (128 : Int) ≤ (c.toNat : Int) := by simpa [uint.Z] using Hif
      omega
    have : utf8Cont c = false := by
      unfold utf8Cont
      simp only [decide_eq_false_iff_not, not_and]
      intro h; omega
    rw [this]
    iapply HΦ
    iframe

end proof

end models_lab.pbcodec
end Perennial

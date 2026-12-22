/-
The proof of `jsoncodec.hexVal` (`Net/Spec/models_lab/jsoncodec/hexVal.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.hexVal
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

theorem hexVal.wp_proof : hexVal.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  try wp_auto
  wp_apply isDigit.wp_proof c
  unfold hexW
  by_cases hd : JsonScan.isDig c = true
  · simp only [hd, ↓reduceIte]
    try wp_auto
    iapply HΦ
    itrivial
  · simp only [Bool.not_eq_true] at hd
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_if_destruct
    · have a1 := Hif
      wp_if_destruct
      · rw [if_pos ⟨a1, Hif⟩]
        iapply HΦ
        itrivial
      have n1 : ¬ (uint.Z (W8 97) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 102)) := fun h => Hif h.2
      rw [if_neg n1]
      wp_if_destruct
      · have a2 := Hif
        wp_if_destruct
        · rw [if_pos ⟨a2, Hif⟩]
          iapply HΦ
          itrivial
        · have n2 : ¬ (uint.Z (W8 65) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 70)) := fun h => Hif h.2
          rw [if_neg n2]
          iapply HΦ
          itrivial
      · have n2 : ¬ (uint.Z (W8 65) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 70)) := fun h => Hif h.1
        rw [if_neg n2]
        iapply HΦ
        itrivial
    have n1 : ¬ (uint.Z (W8 97) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 102)) := fun h => Hif h.1
    rw [if_neg n1]
    wp_if_destruct
    · have a2 := Hif
      wp_if_destruct
      · rw [if_pos ⟨a2, Hif⟩]
        iapply HΦ
        itrivial
      · have n2 : ¬ (uint.Z (W8 65) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 70)) := fun h => Hif h.2
        rw [if_neg n2]
        iapply HΦ
        itrivial
    · have n2 : ¬ (uint.Z (W8 65) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 70)) := fun h => Hif h.1
      rw [if_neg n2]
      iapply HΦ
      itrivial

end proof

end models_lab.jsoncodec
end Perennial

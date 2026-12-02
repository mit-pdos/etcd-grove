/-
The proof of `Net/Spec/models_lab/pbcodec/ConsumeFieldTag.lean`: `ConsumeVarint`, then the field number
`v >> 3` checked and the wire type `v & 7` (`Wire.readTag`).
-/
module

public import Net.Spec.models_lab.pbcodec.ConsumeFieldTag
public import Net.Spec.models_lab.pbcodec.ConsumeVarint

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

theorem ConsumeFieldTag.wp_proof (wp_ConsumeVarint : ConsumeVarint.spec (GF := GF) (hG := hG)) :
    ConsumeFieldTag.spec (GF := GF) (hG := hG) := by
  intro b dq bs
  wp_start as Hb
  wp_auto
  wp_apply wp_ConsumeVarint $$ [$Hb] as %v %n %ok ⟨Hb, %Hr⟩
  cases hrv : EtcdGrove.Wire.readVarint bs with
  | none =>
    rw [hrv] at Hr; subst Hr
    wp_auto
    iapply HΦ; iframe; ipureintro
    simp [EtcdGrove.Wire.readTag, hrv]
  | some p =>
    obtain ⟨x, r⟩ := p
    rw [hrv] at Hr
    obtain ⟨rfl, hv, hn⟩ := Hr
    have hT : EtcdGrove.Wire.readTag (2 ^ 29) bs =
        if x / 8 = 0 ∨ 2 ^ 29 ≤ x / 8 then none else some (x / 8, x % 8, r) := by
      simp only [EtcdGrove.Wire.readTag, hrv]
    have h3 : uint.nat (v >>> W64 3) = x / 8 := by rw [shr3, hv]
    have h7 : uint.nat (v &&& W64 7) = x % 8 := by rw [and7, hv]
    have hx : x < 2 ^ 64 := by rw [← hv]; exact BitVec.isLt v
    wp_auto
    wp_if_destruct
    · -- field number 0
      iapply HΦ; iframe; ipureintro
      have hc : x / 8 = 0 ∨ 2 ^ 29 ≤ x / 8 := Or.inl (by word)
      rw [hT, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · wp_if_destruct
      · -- field number too large
        iapply HΦ; iframe; ipureintro
        have hc : x / 8 = 0 ∨ 2 ^ 29 ≤ x / 8 := Or.inr (by word)
        rw [hT, ite_eq_left_of_eq_true _ _ (eq_true hc)]
      · iapply HΦ; iframe; ipureintro
        have hc : ¬(x / 8 = 0 ∨ 2 ^ 29 ≤ x / 8) := by word
        rw [hT, ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact ⟨rfl, h3, h7, hn⟩

end proof

end models_lab.pbcodec
end Perennial

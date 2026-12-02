/-
The proof of `Net/Spec/models_lab/pbcodec/ConsumeFixed64.lean`: the length check, then 8 loads at
constant indices, or-ed little-endian (`Wire.readFixed 8`, `Wire.leNat`).
-/
module

public import Net.Spec.models_lab.pbcodec.ConsumeFixed64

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

theorem ConsumeFixed64.wp_proof : ConsumeFixed64.spec (GF := GF) (hG := hG) := by
  intro b dq bs
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iframe
    ipureintro
    have : bs.length < 8 := by word
    rw [EtcdGrove.Wire.readFixed_none.2 this]
  · have hl : 8 ≤ bs.length := by word
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, bs = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
      match bs, hl with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
    repeat (
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply wp_load_slice_index b _ _ _ _ (by word) $$ [Hb] as Hb
      · iframe; ipureintro; rfl
      try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    simp only [EtcdGrove.Wire.readFixed, List.length_cons]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    refine ⟨trivial, ?_, rfl⟩
    rw [fixed64_val, leNat8]

end proof

end models_lab.pbcodec
end Perennial

/-
The proof of `jsoncodec.Str` (`Net/Spec/models_lab/jsoncodec/Str.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.Str
public import Net.Spec.models_lab.jsoncodec.byteAt
public import Net.Spec.models_lab.jsoncodec.unquote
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

theorem Str.wp_proof (wp_byteAt : byteAt.spec (GF := GF) (hG := hG))
    (wp_unquote : unquote.spec (GF := GF) (hG := hG)) :
    Str.spec (GF := GF) (hG := hG) := by
  intro b dq bs i hi
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  wp_auto
  ihave IH : iprop(∃ (jw : w64),
      "j" ∷ j_ptr ↦ jw ∗
      "%Hj" ∷ ⌜uint.nat i + 1 ≤ uint.nat jw ∧ uint.nat jw ≤ bs.length ∧
        ∀ k, uint.nat i + 1 ≤ k → k < uint.nat jw → plainB (bs.getD k (W8 0))⌝) $$ [j]
  · iexists (i + W64 1)
    iframe
    ipureintro
    refine ⟨by word, by word, fun k h1 h2 => ?_⟩
    exfalso; have : uint.nat (i + W64 1) = uint.nat i + 1 := by word
    omega
  wp_for IH
  wp_if_destruct
  · have hjl : uint.nat jw < bs.length := by word
    wp_apply wp_byteAt $$ Hs as Hs
    wp_auto
    wp_if_destruct
    · have hq : bs.getD (uint.nat jw) (W8 0) ≠ W8 34 := by
        intro h; apply Hif_1; rw [h]
      wp_apply wp_byteAt $$ Hs as Hs
      wp_auto
      wp_if_destruct
      · wp_apply (wp_unquote b dq bs i hi) $$ Hs as Hs
        try wp_auto
        wp_for_post
        iapply HΦ
        iexact Hs
      wp_if_destruct
      · wp_apply (wp_unquote b dq bs i hi) $$ Hs as Hs
        try wp_auto
        wp_for_post
        iapply HΦ
        iexact Hs
      wp_for_post
      iframe
      iexists (jw + W64 1)
      iframe
      ipureintro
      have e : uint.nat (jw + W64 1) = uint.nat jw + 1 := by word
      rw [e]
      have hc := lt128_of_uintZ _ (by simpa using Hif_3)
      refine ⟨by omega, by omega, fun k h1 h2 => ?_⟩
      rcases Nat.lt_or_ge k (uint.nat jw) with h | h
      · exact Hj.2.2 k h1 h
      · have : k = uint.nat jw := by omega
        subst this
        exact ⟨hq, Hif_2, hc⟩
    · have hend : bs.getD (uint.nat jw) (W8 0) = W8 34 := by simpa using Hif_1
      sorry
  · have hend : uint.nat jw = bs.length := by word
    sorry

end proof

end models_lab.jsoncodec
end Perennial

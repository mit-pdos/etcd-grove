/- The proof of `Net/Spec/net/isZeros.lean`. -/
module

public import Net.Spec.net.isZeros

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem isZeros.wp_proof : isZeros.spec (GF := GF) (hG := hG) := by
  intro p dq n
  wp_start as Hs
  ihave %hl := ownSlice_len _ _ _ $$ Hs
  ihave %hw := ownSlice_wf _ _ _ $$ Hs
  rw [List.length_replicate] at hl
  wp_auto
  ihave HI : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "Hs" ∷ p ↦*{dq} List.replicate n (W8 0) ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k⌝ : IProp GF)
    $$ [i Hs]
  · iexists W64 0; iframe; ipureintro; decide
  wp_for HI
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z p.len := ⟨Hk, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    try wp_auto
    wp_apply (wp_load_slice_index p (sint.Z k) _ dq (W8 0) Hk) $$ [Hs] as Hs
    · iframe; ipureintro
      rw [List.getElem?_replicate, ite_eq_left (by word)]
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1
    iframe
    ipureintro
    word
  · iapply HΦ
    iexact Hs

end proof

end net
end Perennial

/-
The proof of `jsoncodec.signed` (`Net/Spec/models_lab/jsoncodec/signed.lean`): `signedParts`,
then `Digits` past the sign. #85 hashkv2, 2026-12-04.
-/
module

public import Net.Spec.models_lab.jsoncodec.signed
public import Net.Proof.models_lab.jsoncodec.DecBase

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true
set_option maxHeartbeats 2000000

theorem signed.wp_proof (wp_signedParts : signedParts.spec (GF := GF) (hG := hG))
    (wp_Digits : Digits.spec (GF := GF) (hG := hG)) :
    signed.spec (GF := GF) (hG := hG) := by
  intro b dq bs i j mx plus hmx9 hmx63 hj
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  generalize hv : (bs.drop (uint.nat i)).take (uint.nat j - uint.nat i) = v
  have hvl : v.length ≤ uint.nat j - uint.nat i := by rw [← hv]; simp; omega
  wp_auto
  wp_apply (wp_signedParts b dq bs i j plus hj) $$ Hs as Hs
  rw [hv]
  have hoff := sgnPartsV_le v plus
  obtain ⟨neg, off, ok, hsp⟩ : ∃ neg off ok, sgnPartsV v plus = (neg, off, ok) := ⟨_, _, _, rfl⟩
  rw [hsp] at hoff
  simp only at hoff
  have hi64 : uint.nat i < 2 ^ 64 := by word
  have hio : uint.nat i + off < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos off with h0 | h0
    · omega
    · omega
  have hdw : uint.nat (W64 ((uint.nat i + off : Nat) : Int)) = uint.nat i + off :=
    uintNat_W64_of_lt _ hio
  unfold sgnVal
  rw [hsp]
  simp only [models_lab.jsoncodec.Set', models_lab.jsoncodec.Keep, models_lab.jsoncodec.TypeErr]
  try wp_auto
  cases ok with
  | false =>
    try wp_auto
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply HΦ; iexact Hs
  | true =>
    simp only [↓reduceIte]
    try wp_auto
    cases neg with
    | false =>
      try wp_auto
      wp_apply (wp_Digits b dq bs (W64 ((uint.nat i + off : Nat) : Int)) j mx (Or.inl hmx9) hj) $$ Hs as Hs
      rw [hdw, drop_take_off, hv]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases digitsT (v.drop off) (uint.nat mx) with
      | none => try wp_auto
                iapply HΦ; iexact Hs
      | some m => try wp_auto
                  iapply HΦ; iexact Hs
    | true =>
      try wp_auto
      have hm1 : uint.nat (mx + W64 1) = uint.nat mx + 1 := by word
      wp_apply (wp_Digits b dq bs (W64 ((uint.nat i + off : Nat) : Int)) j (mx + W64 1)
        (Or.inl (by rw [hm1]; omega)) hj) $$ Hs as Hs
      rw [hdw, drop_take_off, hv, hm1]
      simp only [↓reduceIte]
      cases digitsT (v.drop off) (uint.nat mx + 1) with
      | none => try wp_auto
                iapply HΦ; iexact Hs
      | some m => try wp_auto
                  simp only []
                  rw [show W64 (-(m : Int)) = -(W64 (m : Int) - W64 1) - W64 1 by word]
                  iapply HΦ; iexact Hs

end proof

end models_lab.jsoncodec
end Perennial

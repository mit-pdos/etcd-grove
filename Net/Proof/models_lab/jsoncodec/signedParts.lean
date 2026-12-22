/-
The proof of `jsoncodec.signedParts` (`Net/Spec/models_lab/jsoncodec/signedParts.lean`). #85 hashkv2,
2026-12-04.
-/
module

public import Net.Spec.models_lab.jsoncodec.signedParts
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

theorem signedParts.wp_proof :
    signedParts.spec (GF := GF) (hG := hG) := by
  intro b dq bs i j plus hj
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  generalize hv : (bs.drop (uint.nat i)).take (uint.nat j - uint.nat i) = v
  try wp_auto
  wp_if_destruct
  · have hv0 : v = [] := by
      rw [← hv]; apply List.eq_nil_of_length_eq_zero; simp; word
    subst hv0
    simp only [sgnPartsV, Nat.add_zero]
    rw [show (W64 (uint.nat i : Int)) = i by word]
    iapply HΦ; iexact Hs
  have hij : uint.nat i < uint.nat j := by word
  ldidx i, c, Hc
  have hvc : ∃ r, v = c :: r := by
    refine ⟨(bs.drop (uint.nat i + 1)).take (uint.nat j - uint.nat i - 1), ?_⟩
    rw [← hv]
    rw [List.drop_eq_getElem_cons (by have := (List.getElem?_eq_some_iff.mp Hc).1; omega)]
    have hc' := (List.getElem?_eq_some_iff.mp Hc).2
    rw [hc', show uint.nat j - uint.nat i = (uint.nat j - uint.nat i - 1) + 1 by omega,
      List.take_succ_cons]
    simp only [Nat.add_sub_cancel]
  obtain ⟨r, rfl⟩ := hvc
  try wp_auto
  wp_if_destruct
  · simp only [sgnPartsV, ↓reduceIte]
    rw [show W64 ((uint.nat i + 1 : Nat) : Int) = i + W64 1 by word]
    iapply HΦ; iexact Hs
  ldagain i, Hc
  try wp_auto
  wp_if_destruct
  · simp only [sgnPartsV, ↓reduceIte, Hif, show (W8 43 : w8) ≠ W8 45 by decide]
    rw [show W64 ((uint.nat i + 1 : Nat) : Int) = i + W64 1 by word]
    iapply HΦ; iexact Hs
  ldagain i, Hc
  wp_apply isDigit.wp_proof c
  by_cases hd : JsonScan.isDig c = true
  · simp only [hd]
    try wp_auto
    simp only [sgnPartsV, ↓reduceIte, hd, Nat.add_zero]
    rw [if_neg (by assumption), if_neg (by assumption)]
    dsimp only
    rw [Nat.add_zero, show (W64 (uint.nat i : Int)) = i by word]
    iapply HΦ; iexact Hs
  · simp only [Bool.not_eq_true] at hd
    simp only [hd]
    try wp_auto
    simp only [sgnPartsV, ↓reduceIte, hd, Nat.add_zero]
    rw [if_neg (by assumption), if_neg (by assumption)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    try dsimp only
    rw [Nat.add_zero, show (W64 (uint.nat i : Int)) = i by word]
    iapply HΦ; iexact Hs

end proof

end models_lab.jsoncodec
end Perennial

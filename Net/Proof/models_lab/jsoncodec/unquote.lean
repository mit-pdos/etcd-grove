/-
The proof of `jsoncodec.unquote` (`Net/Spec/models_lab/jsoncodec/unquote.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.unquote
public import Net.Spec.models_lab.jsoncodec.byteAt
public import Net.Spec.models_lab.jsoncodec.unqStep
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


theorem unquote.wp_proof (wp_byteAt : byteAt.spec (GF := GF) (hG := hG))
    (wp_unqStep : unqStep.spec (GF := GF) (hG := hG)) :
    unquote.spec (GF := GF) (hG := hG) := by
  intro b dq bs i hi
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  try wp_auto
  wp_apply (wp_slice_make2 (V := w8) (W64 0)) as %o0 ⟨Ho, Hocap⟩
  all_goals (first | (ipureintro; word) | skip)
  try wp_auto
  ihave IH : iprop(∃ (jw : w64) (o : GoSlice) (pre : List w8),
      "j" ∷ j_ptr ↦ jw ∗ "out" ∷ out_ptr ↦ o ∗ "Ho" ∷ o ↦* pre ∗
      "Hocap" ∷ ownSliceCap w8 o (DFrac.own 1) ∗
      "%Hj" ∷ ⌜uint.nat i + 1 ≤ uint.nat jw ∧ uint.nat jw ≤ bs.length ∧
        pre ++ unqFrom bs (uint.nat jw) = unqFrom bs (uint.nat i + 1) ∧
        unqEnd bs (uint.nat jw) = unqEnd bs (uint.nat i + 1)⌝) $$ [j out Ho Hocap]
  · iexists (i + W64 1), o0, []
    iframe
    ipureintro
    have e : uint.nat (i + W64 1) = uint.nat i + 1 := by word
    rw [e]
    exact ⟨Nat.le_refl _, by omega, by simp, rfl⟩
  wp_for IH
  wp_if_destruct
  · have hjl : uint.nat jw < bs.length := by word
    wp_apply wp_byteAt $$ Hs as Hs
    try wp_auto
    wp_if_destruct
    · have hq : bs.getD (uint.nat jw) (W8 0) ≠ W8 34 := by
        intro h; rw [h] at Hif; have := go.intoVal_inj Hif; simp at this
      wp_apply wp_unqStep o pre b dq bs jw hjl $$ [$Ho $Hocap $Hs] as %o' ⟨Ho, Hocap, Hs⟩
      try wp_auto
      wp_for_post
      have hst := stepF_bd bs (uint.nat jw)
      iframe
      iexists (W64 (((stepF bs (uint.nat jw)).2 : Nat) : Int)), o', pre ++ (stepF bs (uint.nat jw)).1
      iframe
      ipureintro
      have e : uint.nat (W64 (((stepF bs (uint.nat jw)).2 : Nat) : Int)) = (stepF bs (uint.nat jw)).2 := by
        have := hst.2 hjl; word
      rw [e]
      refine ⟨by omega, hst.2 hjl, ?_, ?_⟩
      · rw [List.append_assoc, ← unqFrom_step bs _ hjl hq]; exact Hj.2.2.1
      · rw [← unqEnd_step bs _ hjl hq]; exact Hj.2.2.2
    · have hq : ¬ (uint.nat jw < bs.length ∧ bs.getD (uint.nat jw) (W8 0) ≠ W8 34) := by
        intro ⟨_, h⟩; apply Hif; simp only [h, decide_false, Bool.not_false]
      have hend : bs.getD (uint.nat jw) (W8 0) = W8 34 := by
        by_cases h : bs.getD (uint.nat jw) (W8 0) = W8 34
        · exact h
        · exfalso; apply Hif; simp only [h, decide_false, Bool.not_false]
      rw [if_pos (by rw [hend]; simp)]
      try wp_auto
      wp_apply wp_bytes_to_string _ pre _ $$ Ho as Ho
      try wp_auto
      have h1 := Hj.2.2.1
      rw [unqFrom_stop bs _ hq, List.append_nil] at h1
      have h2 := Hj.2.2.2
      rw [unqEnd_stop bs _ hq] at h2
      rw [← h1, ← h2, w64_succ jw (by omega)]
      iapply HΦ
      iexact Hs
  · have hq : ¬ (uint.nat jw < bs.length ∧ bs.getD (uint.nat jw) (W8 0) ≠ W8 34) := by
      intro ⟨h, _⟩; word
    try wp_auto
    wp_apply wp_bytes_to_string _ pre _ $$ Ho as Ho
    try wp_auto
    have h1 := Hj.2.2.1
    rw [unqFrom_stop bs _ hq, List.append_nil] at h1
    have h2 := Hj.2.2.2
    rw [unqEnd_stop bs _ hq] at h2
    rw [← h1, ← h2, w64_succ jw (by omega)]
    iapply HΦ
    iexact Hs

end proof

end models_lab.jsoncodec
end Perennial

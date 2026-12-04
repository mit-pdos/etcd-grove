/-
The proof of `jsoncodec.Bool` (`Net/Spec/models_lab/jsoncodec/Bool.lean`; #24 J2 batch 2b), in the
form of dsverify-lab's `String`/`Uint` proofs: `At`, then `ValueEnd` over the scanner's `true`/`false`
literal (`scanL_bool`).
-/
module

public import Net.Spec.models_lab.jsoncodec.Bool
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Spec.models_lab.jsoncodec.ValueEnd
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.Scan.Bounds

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

theorem Bool.wp_proof (wp_At : At.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : ValueEnd.spec (GF := GF) (hG := hG)) :
    Bool.spec (GF := GF) (hG := hG) := by
  intro b dq bs i c hi hc hdone
  obtain ⟨j, hj⟩ : ∃ j, JsonScan.skipEnd bs (uint.nat i) = j := ⟨_, rfl⟩
  rw [hj] at hc hdone ⊢
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  have hjlt : j < bs.length := by
    rcases Nat.lt_or_ge j bs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hc; cases hc
  have hjw : uint.nat (W64 (j : Int)) = j := by word
  have hle := JsonScan.scanL_le (bs.drop j) true
  simp only [List.length_drop] at hle
  simp only [models_lab.jsoncodec.Set', models_lab.jsoncodec.Keep,
    models_lab.jsoncodec.TypeErr]
  wp_auto
  wp_apply (wp_At b dq bs i c hi (by rw [hj]; exact hc)) $$ Hs as Hs
  rw [hj]
  wp_apply (wp_ValueEnd b dq bs (W64 (j : Int)) (by rw [hjw]; omega) (by rw [hjw]; exact hdone)) $$ Hs as Hs
  rw [hjw]
  by_cases ht : c = W8 116
  · simp only [ht, _root_.decide_true, true_or, ↓reduceIte]
    wp_auto
    iapply HΦ; iexact Hs
  · simp only [ht, _root_.decide_false, false_or]
    wp_auto
    by_cases hf : c = W8 102
    · simp only [hf, _root_.decide_true, ↓reduceIte]
      wp_auto
      iapply HΦ; iexact Hs
    · simp only [hf, _root_.decide_false, ↓reduceIte]
      wp_auto
      by_cases hn : c = W8 110
      · simp only [hn, _root_.decide_true, ↓reduceIte]
        wp_auto
        iapply HΦ; iexact Hs
      · simp only [hn, _root_.decide_false, ↓reduceIte]
        wp_auto
        iapply HΦ; iexact Hs
end proof

end models_lab.jsoncodec
end Perennial

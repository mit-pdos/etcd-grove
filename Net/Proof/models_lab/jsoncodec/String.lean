/-
The proof of `jsoncodec.String` (`Net/Spec/models_lab/jsoncodec/String.lean`). Ported from dsverify-lab's `wp_String` (`examples/vr/proof/VsrProof/Proof/jsoncodec/GoDec.lean`,
lab master 915f964).
-/
module

public import Net.Spec.models_lab.jsoncodec.String
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Spec.models_lab.jsoncodec.Str
public import Net.Spec.models_lab.jsoncodec.ValueEnd
public import Net.Proof.models_lab.jsoncodec.Scan.Bounds
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.StrPlain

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

theorem String.wp_proof (wp_At : At.spec (GF := GF) (hG := hG)) (wp_Str : Str.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : ValueEnd.spec (GF := GF) (hG := hG)) :
    String.spec (GF := GF) (hG := hG) := by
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
  simp only [models_lab.jsoncodec.Set', models_lab.jsoncodec.Keep,
    models_lab.jsoncodec.TypeErr]
  wp_auto
  wp_apply (wp_At b dq bs i c hi (by rw [hj]; exact hc)) $$ Hs as Hs
  rw [hj]
  by_cases hq : c = W8 34
  · simp only [hq, decide_true, ↓reduceIte]
    wp_auto
    wp_apply (wp_Str b dq bs (W64 (j : Int)) (by rw [hjw]; exact hjlt)) $$ Hs as Hs
    rw [hjw]
    try wp_auto
    iapply HΦ; iexact Hs
  · have hd := hdone hq
    have hle := JsonScan.scanL_le (bs.drop j) true
    simp only [List.length_drop] at hle
    simp only [hq, decide_false, ↓reduceIte]
    wp_auto
    wp_apply (wp_ValueEnd b dq bs (W64 (j : Int)) (by rw [hjw]; omega) (by rw [hjw]; exact hd)) $$ Hs as Hs
    rw [hjw]
    by_cases hn : c = W8 110
    · simp only [hn, decide_true, ↓reduceIte]
      try wp_auto
      iapply HΦ; iexact Hs
    · simp only [hn, decide_false, ↓reduceIte]
      try wp_auto
      iapply HΦ; iexact Hs
end proof

end models_lab.jsoncodec
end Perennial

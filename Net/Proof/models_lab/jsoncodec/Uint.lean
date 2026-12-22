/-
The proof of `jsoncodec.Uint` (`Net/Spec/models_lab/jsoncodec/Uint.lean`). Ported from dsverify-lab's `wp_Uint` (`examples/vr/proof/VsrProof/Proof/jsoncodec/GoDec.lean`,
lab master 915f964).
-/
module

public import Net.Spec.models_lab.jsoncodec.Uint
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Spec.models_lab.jsoncodec.ValueEnd
public import Net.Spec.models_lab.jsoncodec.Digits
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
set_option maxHeartbeats 2000000

theorem Uint.wp_proof (wp_At : At.spec (GF := GF) (hG := hG)) (wp_ValueEnd : ValueEnd.spec (GF := GF) (hG := hG)) (wp_Digits : Digits.spec (GF := GF) (hG := hG)) :
    Uint.spec (GF := GF) (hG := hG) := by
  intro b dq bs i mx c hmx hi hc hdone
  obtain ⟨j, hj⟩ : ∃ j, JsonScan.skipEnd bs (uint.nat i) = j := ⟨_, rfl⟩
  rw [hj] at hc hdone ⊢
  obtain ⟨n, hnd⟩ : ∃ n, (JsonScan.scanL (bs.drop j) true).2 = n := ⟨_, rfl⟩
  rw [hnd]
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  have hjlt : j < bs.length := by
    rcases Nat.lt_or_ge j bs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hc; cases hc
  have hjw : uint.nat (W64 (j : Int)) = j := by word
  have hle := JsonScan.scanL_le (bs.drop j) true
  simp only [List.length_drop, hnd] at hle
  simp only [models_lab.jsoncodec.Set', models_lab.jsoncodec.Keep,
    models_lab.jsoncodec.TypeErr]
  wp_auto
  wp_apply (wp_At b dq bs i c hi (by rw [hj]; exact hc)) $$ Hs as Hs
  rw [hj]
  wp_apply (wp_ValueEnd b dq bs (W64 (j : Int)) (by rw [hjw]; omega) (by rw [hjw]; exact hdone)) $$ Hs as Hs
  rw [hjw, hnd]
  by_cases hn : c = W8 110
  · have hr : uintRes c ((bs.drop j).take n) (uint.nat mx) = (0, 1) := by
      simp only [uintRes, hn, ↓reduceIte]
    rw [hr]
    simp only [hn, _root_.decide_true, show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]
    wp_auto
    iapply HΦ; iexact Hs
  · simp only [hn, _root_.decide_false]
    wp_auto
    wp_apply isDigit.wp_proof c
    by_cases hd : JsonScan.isDig c = true
    · simp only [hd]
      wp_auto
      wp_apply (wp_Digits b dq bs (W64 (j : Int)) (W64 ((j + n : Nat) : Int)) mx (Or.inl hmx) (by word)) $$ Hs as Hs
      rw [hjw, show uint.nat (W64 ((j + n : Nat) : Int)) - j = n by word]
      cases hdt : digitsT ((bs.drop j).take n) (uint.nat mx) with
      | none =>
        try simp only
        have hr : uintRes c ((bs.drop j).take n) (uint.nat mx) = (0, 2) := by
          simp only [uintRes, hn, hd, hdt, ↓reduceIte]
        rw [hr]
        simp only [show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]
        wp_auto
        iapply HΦ; iexact Hs
      | some x =>
        try simp only
        have hr : uintRes c ((bs.drop j).take n) (uint.nat mx) = (x, 0) := by
          simp only [uintRes, hn, hd, hdt, ↓reduceIte]
        rw [hr]
        simp only [show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]
        wp_auto
        iapply HΦ; iexact Hs
    · have hr : uintRes c ((bs.drop j).take n) (uint.nat mx) = (0, 2) := by
        simp only [uintRes, hn, hd, Bool.false_eq_true, ↓reduceIte]
      rw [hr]
      simp only [Bool.not_eq_true] at hd
      simp only [hd, show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]
      wp_auto
      iapply HΦ; iexact Hs
end proof

end models_lab.jsoncodec
end Perennial

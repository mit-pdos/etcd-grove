/-
The proof of `jsoncodec.Int` (`Net/Spec/models_lab/jsoncodec/Int.lean`): `At`, `ValueEnd`, then `null`
or `signed` and `statusOf` of the value's bytes. #85 hashkv2, 2026-12-04 (as `Uint.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.Int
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
set_option maxHeartbeats 2000000

theorem Int.wp_proof (wp_At : At.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : ValueEnd.spec (GF := GF) (hG := hG))
    (wp_signed : signed.spec (GF := GF) (hG := hG))
    (wp_statusOf : statusOf.spec (GF := GF) (hG := hG)) :
    Int.spec (GF := GF) (hG := hG) := by
  intro b dq bs i mx c hmx hmx63 hi hc hdone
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
  have hkw : uint.nat (W64 ((j + n : Nat) : Int)) = j + n := uintNat_W64_of_lt _ (by omega)
  simp only [models_lab.jsoncodec.Set', models_lab.jsoncodec.Keep,
    models_lab.jsoncodec.TypeErr]
  wp_auto
  wp_apply (wp_At b dq bs i c hi (by rw [hj]; exact hc)) $$ Hs as Hs
  rw [hj]
  wp_apply (wp_ValueEnd b dq bs (W64 (j : Int)) (by rw [hjw]; omega) (by rw [hjw]; exact hdone)) $$ Hs as Hs
  rw [hjw, hnd]
  by_cases hn : c = W8 110
  · have hr : intRes c ((bs.drop j).take n) (uint.nat mx) = (0, 1) := by
      simp only [intRes, hn, ↓reduceIte]
    rw [hr]
    simp only [hn, _root_.decide_true, show ((1 : Nat) : Int) = 1 from rfl]
    try wp_auto
    iapply HΦ; iexact Hs
  · simp only [hn, _root_.decide_false]
    try wp_auto
    wp_apply (wp_signed b dq bs (W64 (j : Int)) (W64 ((j + n : Nat) : Int)) mx false hmx hmx63
      (by rw [hkw]; omega)) $$ Hs as Hs
    wp_apply (wp_statusOf b dq bs (W64 (j : Int)) (W64 ((j + n : Nat) : Int)) mx false hmx hmx63
      (by rw [hkw]; omega)) $$ Hs as Hs
    rw [hjw, hkw, show j + n - j = n by omega]
    have hr : intRes c ((bs.drop j).take n) (uint.nat mx) =
        (sgnVal ((bs.drop j).take n) (uint.nat mx) false,
          sgnStat ((bs.drop j).take n) (uint.nat mx) false) := by
      simp only [intRes, hn, ↓reduceIte]
    rw [hr]
    try wp_auto
    iapply HΦ; iexact Hs

end proof

end models_lab.jsoncodec
end Perennial

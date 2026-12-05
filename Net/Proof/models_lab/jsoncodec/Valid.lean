/-
The proof of `jsoncodec.Valid` (`Net/Spec/models_lab/jsoncodec/Valid.lean`) on one complete value.
Ported from dsverify-lab's `wp_Valid_ok` (`GoEnc.lean`, lab master 915f964).
-/
module

public import Net.Spec.models_lab.jsoncodec.Valid
public import Net.Spec.models_lab.jsoncodec.Scan
public import Net.Spec.models_lab.jsoncodec.SkipSpace
public import Net.Proof.models_lab.jsoncodec.ScanString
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

theorem Valid.wp_proof (wp_Scan : Scan.spec (GF := GF) (hG := hG))
    (wp_SkipSpace : SkipSpace.spec (GF := GF) (hG := hG)) :
    Valid.spec (GF := GF) (hG := hG) := by
  intro b dq bs
  have hle := JsonScan.scanL_le bs true
  by_cases h1 : (JsonScan.scanF bs true).1 = W64 0
  · wp_start as Hs
    ihave %Hlen := ownSlice_len $$ Hs
    have hl63 := len_lt b bs Hlen
    have hn : uint.nat (W64 ((JsonScan.scanL bs true).2 : Int)) = (JsonScan.scanL bs true).2 := by
      simp only [uint.nat, W64, BitVec.toNat_ofInt]
      omega
    wp_auto
    wp_apply (wp_Scan b dq bs true) $$ Hs as Hs
    simp only [JsonScan.scanF] at h1
    simp only [h1, _root_.decide_true, Bool.not_true]
    wp_auto
    wp_apply (wp_SkipSpace b dq bs (W64 ((JsonScan.scanL bs true).2 : Int)) (by rw [hn]; exact hle)) $$ Hs as Hs
    rw [hn]
    have hsk := JsonScan.skipEnd_le bs _ hle
    ihave %Hwf := ownSlice_wf $$ Hs
    have hiff : (W64 (JsonScan.skipEnd bs (JsonScan.scanL bs true).2 : Int) = b.len) ↔ validL bs := by
      unfold validL
      constructor
      · intro h; refine ⟨h1, ?_⟩; word
      · intro h; rw [h.2]; word
    rw [show decide (W64 (JsonScan.skipEnd bs (JsonScan.scanL bs true).2 : Int) = b.len) =
      decide (validL bs) from decide_eq_decide.mpr hiff]
    iapply HΦ
    iframe
  · have hv : ¬ validL bs := fun h => h1 h.1
    rw [decide_eq_false hv]
    wp_start as Hs
    wp_auto
    wp_apply (wp_Scan b dq bs true) $$ Hs as Hs
    wp_if_destruct
    · exfalso
      apply h1
      simp only [JsonScan.scanF]
      simpa using Hif
    · try wp_auto
      iapply HΦ
      iframe
end proof

end models_lab.jsoncodec
end Perennial

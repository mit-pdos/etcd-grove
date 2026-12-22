/-
The proof of `jsoncodec.hex4` (`Net/Spec/models_lab/jsoncodec/hex4.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.hex4
public import Net.Spec.models_lab.jsoncodec.byteAt
public import Net.Spec.models_lab.jsoncodec.hexVal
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

set_option maxHeartbeats 2000000 in
theorem hex4.wp_proof (wp_byteAt : byteAt.spec (GF := GF) (hG := hG))
    (wp_hexVal : hexVal.spec (GF := GF) (hG := hG)) :
    hex4.spec (GF := GF) (hG := hG) := by
  intro b dq bs k hk
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  wp_auto
  wp_if_destruct
  · have hn : ¬ (uint.nat k + 4 ≤ bs.length) := by word
    have e1 : hex4V bs (uint.nat k) = W64 0 := by unfold hex4V; rw [if_neg hn]
    have e2 : hex4Ok bs (uint.nat k) = false := by unfold hex4Ok; simp [hn]
    rw [e1, e2]
    iapply HΦ
    iexact Hs
  · have hy : uint.nat k + 4 ≤ bs.length := by word
    have e1 : uint.nat (k + W64 1) = uint.nat k + 1 := by word
    have e2 : uint.nat (k + W64 2) = uint.nat k + 2 := by word
    have e3 : uint.nat (k + W64 3) = uint.nat k + 3 := by word
    have hv : hex4V bs (uint.nat k) = hexW (bs.getD (uint.nat k) (W8 0)) * W64 4096 +
        hexW (bs.getD (uint.nat k + 1) (W8 0)) * W64 256 + hexW (bs.getD (uint.nat k + 2) (W8 0)) * W64 16 +
        hexW (bs.getD (uint.nat k + 3) (W8 0)) := by
      unfold hex4V; rw [if_pos hy]
    have ho : hex4Ok bs (uint.nat k) = (JsonScan.isHexB (bs.getD (uint.nat k) (W8 0)) &&
        JsonScan.isHexB (bs.getD (uint.nat k + 1) (W8 0)) &&
        JsonScan.isHexB (bs.getD (uint.nat k + 2) (W8 0)) &&
        JsonScan.isHexB (bs.getD (uint.nat k + 3) (W8 0))) := by
      unfold hex4Ok; simp [hy]
    rw [hv, ho]
    repeat' (first | (wp_apply wp_byteAt $$ Hs as Hs) | wp_auto)
    rw [e1, e2, e3]
    cases h0 : JsonScan.isHexB (bs.getD (uint.nat k) (W8 0)) <;>
    cases h1 : JsonScan.isHexB (bs.getD (uint.nat k + 1) (W8 0)) <;>
    cases h2 : JsonScan.isHexB (bs.getD (uint.nat k + 2) (W8 0)) <;>
    cases h3 : JsonScan.isHexB (bs.getD (uint.nat k + 3) (W8 0)) <;>
    (repeat' (first | (wp_apply isHex.wp_proof) | (wp_apply wp_hexVal) | (rw [h0]) | (rw [h1]) | (rw [h2]) | (rw [h3]) | wp_auto)) <;>
    (simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and]
     iapply HΦ
     iexact Hs)

end proof

end models_lab.jsoncodec
end Perennial

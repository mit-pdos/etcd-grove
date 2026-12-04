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

/-- `hex4`'s value: four digits' values (each below 16) as the Go code adds them. -/
theorem hex4_val (a b c d : Nat) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    W64 (a : Int) * W64 4096 + W64 (b : Int) * W64 256 + W64 (c : Int) * W64 16 + W64 (d : Int) =
      W64 ((a * 4096 + b * 256 + c * 16 + d : Nat) : Int) := by
  word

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
    have e1 : hex4N bs (uint.nat k) = 0 := by unfold hex4N; rw [if_neg hn]
    have e2 : hex4Ok bs (uint.nat k) = false := by unfold hex4Ok; simp [hn]
    rw [e1, e2]
    iapply HΦ
    iexact Hs
  · have hy : uint.nat k + 4 ≤ bs.length := by word
    have e1 : uint.nat (k + W64 1) = uint.nat k + 1 := by word
    have e2 : uint.nat (k + W64 2) = uint.nat k + 2 := by word
    have e3 : uint.nat (k + W64 3) = uint.nat k + 3 := by word
    repeat' (first | (wp_apply wp_byteAt $$ Hs as Hs) | (wp_apply wp_isHex) | (wp_apply wp_hexVal)
      | wp_if_destruct | wp_auto)
    all_goals
      rw [e1, e2, e3] at *
      rw [hex4_val _ _ _ _ (hexN_lt _) (hexN_lt _) (hexN_lt _) (hexN_lt _)]
      have hv : hex4N bs (uint.nat k) = hexN (bs.getD (uint.nat k) (W8 0)) * 4096 +
          hexN (bs.getD (uint.nat k + 1) (W8 0)) * 256 + hexN (bs.getD (uint.nat k + 2) (W8 0)) * 16 +
          hexN (bs.getD (uint.nat k + 3) (W8 0)) := by
        unfold hex4N; rw [if_pos hy]
      rw [hv]
    all_goals
      first
      | (have ho : hex4Ok bs (uint.nat k) = false := by unfold hex4Ok; simp_all
         rw [ho]; iapply HΦ; iexact Hs)
      | (have ho : hex4Ok bs (uint.nat k) = JsonScan.isHexB (bs.getD (uint.nat k + 3) (W8 0)) := by
           unfold hex4Ok; simp_all
         rw [ho]; iapply HΦ; iexact Hs)

end proof

end models_lab.jsoncodec
end Perennial

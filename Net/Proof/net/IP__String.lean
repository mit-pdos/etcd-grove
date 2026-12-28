/- The proof of `Net/Spec/net/IP__String.lean`. -/
module

public import Net.Spec.net.IP__String
public import Net.Spec.net.IP__appendTo

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem IP.String.wp_proof
    (wp_appendTo : IP.appendTo.spec (GF := GF) (hG := hG)) : IP.String.spec (GF := GF) (hG := hG) := by
  intro ip dq b
  wp_start as Hs
  ihave %hl := ownSlice_len _ _ _ $$ Hs
  rw [net.netip.V4.in6_length] at hl
  have hlen : ip.len = W64 16 := by word
  wp_auto
  rw [hlen, decide_eq_false (show ¬ W64 16 = W64 0 by decide)]
  wp_auto
  rw [hlen, decide_eq_false (show ¬ W64 16 = W64 4 by decide)]
  wp_auto
  repeat (first | rw [hlen] | rw [decide_eq_false (show ¬ W64 16 = W64 4 by decide)] | rw [decide_eq_true (rfl : W64 16 = W64 16)] | wp_auto)
  wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 39) ⟨by decide, by decide⟩ as %buf ⟨Hb, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap buf $$ Hcap
  try wp_auto
  wp_apply wp_appendTo ip dq b buf _ $$ [$Hs $Hb $Hcap] as %buf' ⟨Hb, -⟩
  try wp_auto
  rw [show List.replicate 0 (zero_val w8) ++ b.text = b.text from rfl]
  wp_apply wp_bytes_to_string buf' b.text (DFrac.own 1) $$ Hb as -
  try wp_auto
  iapply HΦ
  itrivial

end proof

end net
end Perennial

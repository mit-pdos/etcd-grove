/- The proof of `Net/Spec/net/IP__To4.lean`. -/
module

public import Net.Spec.net.IP__To4
public import Net.Spec.net.isZeros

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

theorem in6_split (b : net.netip.V4) :
    b.in6 = List.replicate 10 (W8 0) ++ [W8 255, W8 255, b.b0, b.b1, b.b2, b.b3] := rfl

theorem IP.To4.wp_proof
    (wp_isZeros : isZeros.spec (GF := GF) (hG := hG)) : IP.To4.spec (GF := GF) (hG := hG) := by
  intro ip dq b
  wp_start as Hs
  ihave %hl := ownSlice_len _ _ _ $$ Hs
  ihave %hw := ownSlice_wf _ _ _ $$ Hs
  rw [net.netip.V4.in6_length] at hl
  have hlen : ip.len = W64 16 := by word
  wp_auto
  rw [hlen, decide_eq_false (show ¬ W64 16 = W64 4 by decide)]
  wp_auto
  rw [hlen, decide_eq_true (rfl : W64 16 = W64 16)]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 10) ∧ sint.Z (W64 10) ≤ sint.Z ip.cap by
    rw [hlen] at hw; word)]
  try wp_auto
  ihave ⟨H1, H2⟩ := (ownSlice_split_all (W64 10) ip dq b.in6 (by rw [hlen]; decide)).1 $$ Hs
  rw [show sint.nat (W64 10) = 10 by decide, show b.in6.take 10 = List.replicate 10 (W8 0) from rfl]
  wp_apply wp_isZeros _ dq 10 $$ [$H1] as H1
  try wp_auto
  ihave Hs := (ownSlice_split_all (W64 10) ip dq b.in6 (by rw [hlen]; decide)).2 $$ [H1 H2]
  · rw [show sint.nat (W64 10) = 10 by decide, show b.in6.take 10 = List.replicate 10 (W8 0) from rfl]
    iframe H1 H2
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 10) ∧ sint.Z (W64 10) < sint.Z ip.len by rw [hlen]; decide)]
  try wp_auto
  wp_apply wp_load_slice_index ip (sint.Z (W64 10)) _ dq (W8 255) (by decide) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  try wp_auto
  try rw [decide_eq_true (rfl : W8 255 = W8 255)]
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 11) ∧ sint.Z (W64 11) < sint.Z ip.len by rw [hlen]; decide)]
  try wp_auto
  wp_apply wp_load_slice_index ip (sint.Z (W64 11)) _ dq (W8 255) (by decide) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  try wp_auto
  try rw [decide_eq_true (rfl : W8 255 = W8 255)]
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 12) ∧ sint.Z (W64 12) ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z ip.cap by
    rw [hlen] at hw; word)]
  try wp_auto
  iapply HΦ
  iexact Hs

end proof

end net
end Perennial

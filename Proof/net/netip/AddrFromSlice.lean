/- The proof of `Spec/net/netip/AddrFromSlice.lean`. -/
module
public import Spec.net.netip.AddrFromSlice
public import Spec.net.netip.AddrFrom4

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem AddrFromSlice.wp_proof
    (wp_AddrFrom4 : AddrFrom4.spec (GF := GF) (hG := hG)) : AddrFromSlice.spec (GF := GF) (hG := hG) := by
  intro b sl dq
  wp_start as Hs
  ihave %hl := ownSlice_len _ _ _ $$ Hs
  rw [V4.bytes_length] at hl
  wp_auto
  rw [decide_eq_true (show sl.len = W64 4 by word)]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by word)]
  try wp_auto
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ dq b.b0 (by decide) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sl.len by word)]
  try wp_auto
  wp_apply wp_load_slice_index sl (sint.Z (W64 1)) _ dq b.b1 (by decide) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) < sint.Z sl.len by word)]
  try wp_auto
  wp_apply wp_load_slice_index sl (sint.Z (W64 2)) _ dq b.b2 (by decide) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 3) ∧ sint.Z (W64 3) < sint.Z sl.len by word)]
  try wp_auto
  wp_apply wp_load_slice_index sl (sint.Z (W64 3)) _ dq b.b3 (by decide) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  try wp_auto
  rw [show [b.b0, b.b1, b.b2, b.b3] = b.bytes from rfl]
  wp_apply wp_AddrFrom4 b as %a #Ha
  try wp_auto
  iapply HΦ
  iframe Ha Hs

end net.netip
end Perennial

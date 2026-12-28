/- The proof of `Spec/net/netip/Addr__As16.lean`. -/
module
public import Spec.net.netip.Addr__As16
public import Perennial.Proof.internal.byteorder.Link

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem Addr.As16.wp_proof : Addr.As16.spec (GF := GF) (hG := hG) := by
  intro b a
  wp_start as #Ha
  unfold isAddr4
  icases Ha with ⟨%p, -, -, %ha⟩
  subst ha
  wp_auto
  have hz : _root_.Perennial.zero_val (GoArray w8 16) =
    array.mk 16 (List.replicate 8 (0 : w8) ++ List.replicate 8 (0 : w8)) := rfl
  have h8 : sint.Z (W64 8) = 8 := by decide
  rw [hz, show W64 8 - W64 0 = W64 8 by decide, show W64 16 - W64 0 = W64 16 by decide,
    show sint.Z (W64 0) = 0 by decide, go.arrayIndexRef_0]
  ihave ⟨H1, H2⟩ := (array16_split a16_ptr (List.replicate 8 (0 : w8)) (List.replicate 8 (0 : w8)) rfl).1 $$ a16
  ihave H1 := slice_of_array a16_ptr (W64 8) (W64 16) (List.replicate 8 (0 : w8)) (by decide) $$ [H1]
  · iexact H1
  ihave H2 := slice_of_array (arrayIndexRef w8 8 a16_ptr) (W64 8) (W64 8) (List.replicate 8 (0 : w8)) (by decide) $$ [H2]
  · iexact H2
  rw [← List.append_nil (List.replicate 8 (0 : w8))]
  wp_apply internal.byteorder.wp_BEPutUint64 _ (List.replicate 8 (0 : w8)) [] _ rfl $$ [H1] as H1
  · iexact H1
  try wp_auto
  rw [h8, show W64 16 - W64 8 = W64 8 by decide]
  wp_apply internal.byteorder.wp_BEPutUint64 _ (List.replicate 8 (0 : w8)) [] _ rfl $$ [H2] as H2
  · iexact H2
  try wp_auto
  rw [List.append_nil, List.append_nil]
  ihave H1 := array_of_slice _ _ _ _ (by decide) $$ H1
  ihave H2 := array_of_slice _ _ _ _ (by decide) $$ H2
  rw [h8]
  ihave a16 := (array16_split a16_ptr (u64Le (W64 0)).reverse (u64Le b.lo).reverse
      (by rw [List.length_reverse, u64Le_length])).2 $$ [H1 H2]
  · iframe H1 H2
  rw [V4.in6_u64]
  wp_auto
  iapply HΦ
  itrivial

end net.netip
end Perennial

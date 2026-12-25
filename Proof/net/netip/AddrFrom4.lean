/- The proof of `Spec/net/netip/AddrFrom4.lean`. -/
module
public import Spec.net.netip.AddrFrom4

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem AddrFrom4.wp_proof : AddrFrom4.spec (GF := GF) (hG := hG) := by
  intro a4
  wp_start as -
  ihave #Hi := netipInit_access $$ Hpkg
  unfold netipInit
  icases Hi with ⟨#Hz0, %p, #Hz4, #Hp⟩
  wp_auto
  obtain ⟨arr⟩ := a4
  ihave %Hlen := array_len _ _ _ _ $$ addr
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ b0 b1 b2 b3, arr = [b0, b1, b2, b3] := by
    match arr, Hlen with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  ihave ⟨Hb, Hcl⟩ := array_acc (V := w8) addr_ptr 0 _ 4 _ b0 (by omega) rfl $$ addr
  rw [show sint.Z (W64 0) = 0 by decide]
  wp_auto
  ihave addr := Hcl $$ %b0 Hb
  ihave ⟨Hb, Hcl⟩ := array_acc (V := w8) addr_ptr 1 _ 4 _ b1 (by omega) rfl $$ addr
  rw [show sint.Z (W64 1) = 1 by decide]
  wp_auto
  ihave addr := Hcl $$ %b1 Hb
  ihave ⟨Hb, Hcl⟩ := array_acc (V := w8) addr_ptr 2 _ 4 _ b2 (by omega) rfl $$ addr
  rw [show sint.Z (W64 2) = 2 by decide]
  wp_auto
  ihave addr := Hcl $$ %b2 Hb
  ihave ⟨Hb, Hcl⟩ := array_acc (V := w8) addr_ptr 3 _ 4 _ b3 (by omega) rfl $$ addr
  rw [show sint.Z (W64 3) = 3 by decide]
  wp_auto
  iapply HΦ
  unfold isV4
  iexact Hp

end net.netip
end Perennial

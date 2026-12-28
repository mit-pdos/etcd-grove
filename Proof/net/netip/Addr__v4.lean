/- The proof of `Spec/net/netip/Addr__v4.lean`. -/
module
public import Spec.net.netip.Addr__v4

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem Addr.v4.wp_proof : Addr.v4.spec (GF := GF) (hG := hG) := by
  intro b a i x hlo hx
  wp_start as -
  wp_auto
  rw [hlo]
  have hi : i.toNat < 4 := by
    have := (List.getElem?_eq_some_iff.1 hx).1
    rwa [V4.bytes_length] at this
  obtain ⟨e0, e1, e2, e3⟩ := V4.lo_bytes b
  have hr : W8 (uint.Z (b.lo >>> W64 (uint.Z ((W8 3 - i) * W8 8)))) = x := by
    have : i = W8 0 ∨ i = W8 1 ∨ i = W8 2 ∨ i = W8 3 := by
      have h : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 := by omega
      rcases h with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases this with rfl | rfl | rfl | rfl
    · rw [show W64 (uint.Z ((W8 3 - W8 0) * W8 8)) = W64 24 by decide, e0]; exact Option.some.inj hx
    · rw [show W64 (uint.Z ((W8 3 - W8 1) * W8 8)) = W64 16 by decide, e1]; exact Option.some.inj hx
    · rw [show W64 (uint.Z ((W8 3 - W8 2) * W8 8)) = W64 8 by decide, e2]; exact Option.some.inj hx
    · rw [show W64 (uint.Z ((W8 3 - W8 3) * W8 8)) = W64 0 by decide, e3]; exact Option.some.inj hx
  rw [hr]
  iapply HΦ
  itrivial

end net.netip
end Perennial

/-
What the specs of `net/netip` on an IPv4 address say (`isV4`), and an array as the slice of it (real start-up, 2026-12-24).
-/
module
public import Proof.net.netip.PkgInit

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

/-- An IPv4 address: its detail is `z4`'s, no zone. -/
def isV4 (a : Addr) : IProp GF :=
  unique.handleOf a.z'.value' (zero_val addrDetail)

instance isV4_persistent (a : Addr) : Persistent (isV4 (GF := GF) a) := by unfold isV4; infer_instance

/-! ## An array and the slices of it -/

theorem slice_of_array (l : Loc) (k c : w64) (vs : List w8) (h : sint.Z k ≤ sint.Z c) :
    (typedPointsto l (array.mk (sint.Z k) vs) (DFrac.own 1) : IProp GF) ⊢ slice.mk l k c ↦* vs := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro H
  iright
  iframe H
  ipureintro; exact h

theorem array_of_slice (l : Loc) (k c : w64) (vs : List w8) (h : k ≠ 0) :
    (slice.mk l k c ↦* vs : IProp GF) ⊢ typedPointsto l (array.mk (sint.Z k) vs) (DFrac.own 1) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨H, -⟩)
  · exact absurd ((slice_mk_eq_nil _ _ _).1 H.1).2.1 h
  · iexact H

theorem array16_split (l : Loc) (x y : List w8) (hx : x.length = 8) :
    (typedPointsto l (array.mk 16 (x ++ y) : GoArray w8 16) (DFrac.own 1) : IProp GF) ⊣⊢
      iprop(typedPointsto l (array.mk 8 x : GoArray w8 8) (DFrac.own 1) ∗
        typedPointsto (arrayIndexRef w8 8 l) (array.mk 8 y : GoArray w8 8) (DFrac.own 1)) := by
  have h := array_split (GF := GF) (V := w8) (W64 8) l (DFrac.own 1) 16 (array.mk 16 (x ++ y)) (by decide)
  have h8 : sint.Z (W64 8) = 8 := by decide
  have h8n : sint.nat (W64 8) = 8 := by decide
  rw [h8, h8n, List.take_left' hx, List.drop_left' hx] at h
  exact h

end net.netip
end Perennial

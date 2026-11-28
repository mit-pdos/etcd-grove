/-
**The digest's first eight bytes, copied** (etcd-io/etcd#21804, 2026-11-28): `computeMemberID` and
`genID` now copy the digest's first eight bytes into a zeroed `[20]byte` (`hash := [20]byte{}`,
`copy(hash[:], h[:8])`) and decode `hash[:8]`. The array-slice conversions their proofs use. Lean-first.
A defs module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- SHA-1's digest has 20 bytes. -/
theorem membership.sha1_length (m : List w8) : (crypto.sha1.sha1 m).length = 20 := by
  unfold crypto.sha1.sha1
  simp [crypto.sha1.bytes32]

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A whole byte array as the slice `a[0:n]` (`a[:]`). -/
theorem membership.array_slice0 (l : Loc) (n : Int) (a : GoArray w8 n) (hn : n < 2 ^ 63) :
    (l ↦ a : IProp GF) ⊢
      slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 n - W64 0) (W64 n - W64 0) ↦* a.arr := by
  iintro Ha
  icases array_len _ _ _ _ $$ Ha with %Hlen
  have h0 : sint.Z (W64 0) = 0 := rfl
  rw [h0, go.arrayIndexRef_0, show W64 n - W64 0 = W64 n by simp]
  iapply slice_array l n a (by omega) $$ Ha

/-- Back: the slice `a[0:n]` as the array. -/
theorem membership.slice0_array (l : Loc) (n : Int) (vs : List w8) (hn : 0 < n ∧ n < 2 ^ 63) :
    (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 n - W64 0) (W64 n - W64 0) ↦* vs : IProp GF) ⊢
      l ↦ (array.mk n vs : GoArray w8 n) := by
  have h0 : sint.Z (W64 0) = 0 := rfl
  rw [h0, go.arrayIndexRef_0, show W64 n - W64 0 = W64 n by simp]
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨H, %_⟩)
  · exfalso
    obtain ⟨H, _⟩ := H
    have := congrArg GoSlice.len H
    simp only [slice.nil] at this
    revert this; word
  · have : sint.Z (W64 n) = n := by word
    simp only
    rw [this]
    iexact H

/-- `a[0:8]` of a 20-byte array (the array's other bytes dropped). -/
theorem membership.array20_prefix8 (p : Loc) (bs : List w8) :
    (p ↦ (array.mk 20 bs : GoArray w8 20) : IProp GF) ⊢
      slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) p) (W64 8 - W64 0) (W64 20 - W64 0) ↦*
        bs.take 8 := by
  iintro Ha
  icases (array_split (W64 8) p (DFrac.own 1) 20 (array.mk 20 bs) ⟨by decide, by decide⟩).1 $$ Ha
    with ⟨H1, -⟩
  have h0 : sint.Z (W64 0) = 0 := rfl
  have e1 : (W64 8 - W64 0 : w64) = W64 8 := by decide
  have e2 : (W64 20 - W64 0 : w64) = W64 20 := by decide
  have e3 : sint.nat (W64 8) = 8 := by decide
  rw [h0, go.arrayIndexRef_0, e1, e2, e3]
  rw [ownSlice_unseal]; unfold ownSliceDef
  iright
  simp only
  iframe H1
  ipureintro; decide

/-- What `copy(hash[:], h[:8])` leaves in the zeroed 20 bytes: the eight copied, then zeros. -/
theorem membership.copy8_take (H : List w8) (hl : 8 ≤ H.length) :
    ((H.take 8).take (List.replicate 20 (zero_val w8)).length ++
      (List.replicate 20 (zero_val w8)).drop (H.take 8).length).take 8 = H.take 8 := by
  have h8 : (H.take 8).length = 8 := by rw [List.length_take]; omega
  rw [List.length_replicate, h8, List.take_of_length_le (show (H.take 8).length ≤ 20 by omega),
    List.take_append_of_le_length (Nat.le_of_eq h8.symm), List.take_of_length_le (Nat.le_of_eq h8)]

end lemmas

end EtcdGrove
end Perennial

/-
The vocabulary of `pbcodec`'s decoder specs (#37 stage S3c): `Wire.lean`'s reader and its facts
(`Proof/google_golang_org/protobuf/proto/WireRead.lean`), and the facts about Go's words the proofs
use to read `readVarint`'s and `readFixed`'s values off the code's shifts and ors.
-/
module

public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.google_golang_org.protobuf.proto.WireRead

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

namespace models_lab.pbcodec

open EtcdGrove

/-- `acc ||| (x << k)` is an addition when `acc` is below `2^k` and the shifted value fits. -/
theorem or_shl_add {w : Nat} (acc x : BitVec w) (k : Nat) (hacc : acc.toNat < 2 ^ k)
    (hx : x.toNat * 2 ^ k < 2 ^ w) : (acc ||| (x <<< k)).toNat = acc.toNat + x.toNat * 2 ^ k := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx, Nat.or_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq, Nat.add_comm]

/-- Go's `y & 0x7f` on a `uint64`. -/
theorem and127 (y : w64) : uint.nat (y &&& W64 127) = uint.nat y % 128 := by
  simp only [uint.nat]
  have : (W64 127) = BitVec.ofNat 64 (2 ^ 7 - 1) := rfl
  rw [this, BitVec.toNat_and]
  have h := Nat.and_two_pow_sub_one_eq_mod y.toNat 7
  simp only [BitVec.toNat_ofNat] at h ⊢
  rw [show (2 ^ 7 - 1) % 2 ^ 64 = 2 ^ 7 - 1 by decide, h]

/-- **`ConsumeVarint`'s step**: `v | (y&0x7f)<<(7*i)` adds the byte's low seven bits at position
`7i`, when `v` holds the first `i` bytes' and the result fits. -/
theorem varintStep (v y i : w64) (hi : uint.nat i ≤ 9) (hv : uint.nat v < 2 ^ (7 * uint.nat i))
    (hy : uint.nat y % 128 * 2 ^ (7 * uint.nat i) < 2 ^ 64) :
    uint.nat (v ||| ((y &&& W64 127) <<< (W64 7 * i))) =
      uint.nat v + uint.nat y % 128 * 2 ^ (7 * uint.nat i) := by
  have hs : (W64 7 * i).toNat = 7 * uint.nat i := by
    simp only [uint.nat] at hi ⊢
    rw [BitVec.toNat_mul]
    have : (W64 7).toNat = 7 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.shiftLeft_eq', hs]
  have ha := and127 y
  simp only [uint.nat] at ha hv hy ⊢
  rw [or_shl_add _ _ _ hv (by rw [ha]; exact hy), ha]

/-- The varint's value is below `2^64` at the 10th byte, if that is 0 or 1. -/
theorem varint_fits (i yv : Nat) (hi : i ≤ 9) (h9 : i = 9 → yv ≤ 1) :
    yv % 128 * 2 ^ (7 * i) < 2 ^ 64 := by
  by_cases e : i = 9
  · subst e
    have := h9 rfl
    have : yv % 128 ≤ 1 := Nat.le_trans (Nat.mod_le _ _) this
    have h63 : (2 : Nat) ^ (7 * 9) = 2 ^ 63 := rfl
    rw [h63]
    calc yv % 128 * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ this
      _ < 2 ^ 64 := by decide
  · have hl : yv % 128 < 128 := Nat.mod_lt _ (by decide)
    have : 2 ^ (7 * i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    calc yv % 128 * 2 ^ (7 * i) ≤ 127 * 2 ^ 56 :=
          Nat.mul_le_mul (by omega) this
      _ < 2 ^ 64 := by decide

/-- A byte's value as a `uint64` (Go's `uint64(b)`). -/
theorem byteW64 (b : w8) : uint.nat (W64 (uint.Z b)) = b.toNat := by
  simp only [uint.nat, uint.Z, W64]
  rw [BitVec.toNat_ofInt]
  have := b.isLt
  omega

/-- A byte's value as a `uint32` (Go's `uint32(b)`). -/
theorem byteW32 (b : w8) : uint.nat (W32 (uint.Z b)) = b.toNat := by
  simp only [uint.nat, uint.Z, W32]
  rw [BitVec.toNat_ofInt]
  have := b.isLt
  omega

/-- `readFixed`'s value of four bytes. -/
theorem leNat4 (b0 b1 b2 b3 : w8) (rest : List w8) :
    Wire.leNat ((b0 :: b1 :: b2 :: b3 :: rest).take 4) =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 := by
  simp only [List.take, Wire.leNat]
  omega

/-- `readFixed`'s value of eight bytes. -/
theorem leNat8 (b0 b1 b2 b3 b4 b5 b6 b7 : w8) (rest : List w8) :
    Wire.leNat ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).take 8) =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 + b4.toNat * 2 ^ 32 +
        b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
  simp only [List.take, Wire.leNat]
  omega

end models_lab.pbcodec
end Perennial

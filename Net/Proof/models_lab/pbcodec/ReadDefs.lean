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

/-- Go's `v >> 3` on a `uint64` (a tag's field number). -/
theorem shr3 (x : w64) : uint.nat (x >>> W64 3) = uint.nat x / 8 := by
  show (x >>> W64 3).toNat = x.toNat / 8
  have : (W64 3).toNat = 3 := rfl
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, this, Nat.shiftRight_eq_div_pow]

/-- Go's `v & 7` on a `uint64` (a tag's wire type). -/
theorem and7 (y : w64) : uint.nat (y &&& W64 7) = uint.nat y % 8 := by
  simp only [uint.nat]
  have : (W64 7) = BitVec.ofNat 64 (2 ^ 3 - 1) := rfl
  rw [this, BitVec.toNat_and]
  have h := Nat.and_two_pow_sub_one_eq_mod y.toNat 3
  simp only [BitVec.toNat_ofNat] at h ⊢
  rw [show (2 ^ 3 - 1) % 2 ^ 64 = 2 ^ 3 - 1 by decide, h]

/-- A byte's value as a `uint64` (Go's `uint64(b)`). -/
theorem byteW64 (b : w8) : uint.nat (W64 (uint.Z b)) = b.toNat := by
  simp only [uint.nat, uint.Z, W64]
  rw [BitVec.toNat_ofInt]
  have := b.isLt
  omega

theorem byteW64Z (b : w8) : uint.Z (W64 (uint.Z b)) = (b.toNat : Int) := by
  have h := byteW64 b
  simp only [uint.nat] at h
  have e : uint.Z (W64 (uint.Z b)) = ((W64 (uint.Z b)).toNat : Int) := rfl
  rw [e, h]

/-- A byte's value as a `uint32` (Go's `uint32(b)`). -/
theorem byteW32 (b : w8) : uint.nat (W32 (uint.Z b)) = b.toNat := by
  simp only [uint.nat, uint.Z, W32]
  rw [BitVec.toNat_ofInt]
  have := b.isLt
  omega

/-- `ConsumeFixed32`'s value: `uint32(b0) | uint32(b1)<<8 | uint32(b2)<<16 | uint32(b3)<<24`. -/
theorem fixed32_val (b0 b1 b2 b3 : w8) :
    uint.nat (W32 (uint.Z b0) ||| W32 (uint.Z b1) <<< W64 8 ||| W32 (uint.Z b2) <<< W64 16 |||
      W32 (uint.Z b3) <<< W64 24) =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 := by
  have e0 := byteW32 b0
  have e1 := byteW32 b1
  have e2 := byteW32 b2
  have e3 := byteW32 b3
  simp only [uint.nat] at e0 e1 e2 e3 ⊢
  have l0 := b0.isLt
  have l1 := b1.isLt
  have l2 := b2.isLt
  have l3 := b3.isLt
  have h8 : (W64 8).toNat = 8 := rfl
  have h16 : (W64 16).toNat = 16 := rfl
  have h24 : (W64 24).toNat = 24 := rfl
  simp only [BitVec.shiftLeft_eq', h8, h16, h24]
  have t1 : (W32 (uint.Z b0) ||| W32 (uint.Z b1) <<< 8).toNat = b0.toNat + b1.toNat * 2 ^ 8 := by
    rw [or_shl_add _ _ 8 (by rw [e0]; omega) (by rw [e1]; omega), e0, e1]
  have t2 : (W32 (uint.Z b0) ||| W32 (uint.Z b1) <<< 8 ||| W32 (uint.Z b2) <<< 16).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 := by
    rw [or_shl_add _ _ 16 (by rw [t1]; omega) (by rw [e2]; omega), t1, e2]
  rw [or_shl_add _ _ 24 (by rw [t2]; omega) (by rw [e3]; omega), t2, e3]

/-- `ConsumeFixed64`'s value: the eight bytes `uint64(bi)<<(8i)` or-ed. -/
theorem fixed64_val (b0 b1 b2 b3 b4 b5 b6 b7 : w8) :
    uint.nat (W64 (uint.Z b0) ||| W64 (uint.Z b1) <<< W64 8 ||| W64 (uint.Z b2) <<< W64 16 |||
      W64 (uint.Z b3) <<< W64 24 ||| W64 (uint.Z b4) <<< W64 32 ||| W64 (uint.Z b5) <<< W64 40 |||
      W64 (uint.Z b6) <<< W64 48 ||| W64 (uint.Z b7) <<< W64 56) =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 + b4.toNat * 2 ^ 32 +
        b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
  have e0 := byteW64 b0
  have e1 := byteW64 b1
  have e2 := byteW64 b2
  have e3 := byteW64 b3
  have e4 := byteW64 b4
  have e5 := byteW64 b5
  have e6 := byteW64 b6
  have e7 := byteW64 b7
  simp only [uint.nat] at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
  have l0 := b0.isLt
  have l1 := b1.isLt
  have l2 := b2.isLt
  have l3 := b3.isLt
  have l4 := b4.isLt
  have l5 := b5.isLt
  have l6 := b6.isLt
  have l7 := b7.isLt
  have h8 : (W64 8).toNat = 8 := rfl
  have h16 : (W64 16).toNat = 16 := rfl
  have h24 : (W64 24).toNat = 24 := rfl
  have h32 : (W64 32).toNat = 32 := rfl
  have h40 : (W64 40).toNat = 40 := rfl
  have h48 : (W64 48).toNat = 48 := rfl
  have h56 : (W64 56).toNat = 56 := rfl
  simp only [BitVec.shiftLeft_eq', h8, h16, h24, h32, h40, h48, h56]
  have t1 : (W64 (uint.Z b0) ||| W64 (uint.Z b1) <<< 8).toNat = b0.toNat + b1.toNat * 2 ^ 8 := by
    rw [or_shl_add _ _ 8 (by rw [e0]; omega) (by rw [e1]; omega), e0, e1]
  have t2 : (W64 (uint.Z b0) ||| W64 (uint.Z b1) <<< 8 ||| W64 (uint.Z b2) <<< 16).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 := by
    rw [or_shl_add _ _ 16 (by rw [t1]; omega) (by rw [e2]; omega), t1, e2]
  have t3 : (W64 (uint.Z b0) ||| W64 (uint.Z b1) <<< 8 ||| W64 (uint.Z b2) <<< 16 |||
      W64 (uint.Z b3) <<< 24).toNat = b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 +
        b3.toNat * 2 ^ 24 := by
    rw [or_shl_add _ _ 24 (by rw [t2]; omega) (by rw [e3]; omega), t2, e3]
  have t4 : (W64 (uint.Z b0) ||| W64 (uint.Z b1) <<< 8 ||| W64 (uint.Z b2) <<< 16 |||
      W64 (uint.Z b3) <<< 24 ||| W64 (uint.Z b4) <<< 32).toNat = b0.toNat + b1.toNat * 2 ^ 8 +
        b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 + b4.toNat * 2 ^ 32 := by
    rw [or_shl_add _ _ 32 (by rw [t3]; omega) (by rw [e4]; omega), t3, e4]
  have t5 : (W64 (uint.Z b0) ||| W64 (uint.Z b1) <<< 8 ||| W64 (uint.Z b2) <<< 16 |||
      W64 (uint.Z b3) <<< 24 ||| W64 (uint.Z b4) <<< 32 ||| W64 (uint.Z b5) <<< 40).toNat =
        b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 + b4.toNat * 2 ^ 32 +
          b5.toNat * 2 ^ 40 := by
    rw [or_shl_add _ _ 40 (by rw [t4]; omega) (by rw [e5]; omega), t4, e5]
  have t6 : (W64 (uint.Z b0) ||| W64 (uint.Z b1) <<< 8 ||| W64 (uint.Z b2) <<< 16 |||
      W64 (uint.Z b3) <<< 24 ||| W64 (uint.Z b4) <<< 32 ||| W64 (uint.Z b5) <<< 40 |||
      W64 (uint.Z b6) <<< 48).toNat =
        b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 + b4.toNat * 2 ^ 32 +
          b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 := by
    rw [or_shl_add _ _ 48 (by rw [t5]; omega) (by rw [e6]; omega), t5, e6]
  rw [or_shl_add _ _ 56 (by rw [t6]; omega) (by rw [e7]; omega), t6, e7]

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

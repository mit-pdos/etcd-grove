/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/walMetaReadVarint.lean`. The loop invariant at
byte `k`: the value read so far `v` is below `2^(7k)`, and the bytes from `i + k` on are a varint tail
(`Wire.readVarintK k`) of value `w` before `rest`, with `V = v + 2^(7k) * w`. A byte at or past the end,
or a tenth byte above 1, would make `readVarintK` fail, so the panics are unreachable; each round adds
the byte's low seven bits at `7k` (`walMeta_or_shift`: below `2^(7k)`, `|` is `+`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.walMetaReadVarint

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- `v | A << s` is `v + A * 2^s` when `v < 2^s` and `A * 2^s` fits. -/
theorem walMeta_or_shift (v A : w64) (s : Nat) (hv : v.toNat < 2 ^ s) (hA : A.toNat * 2 ^ s < 2 ^ 64) :
    (v ||| (A <<< s)).toNat = v.toNat + A.toNat * 2 ^ s := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hA, Nat.or_comm,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hv]
  omega

/-- The bytes from `j` on, when `j` is in bounds: the byte at `j`, then those from `j + 1`. -/
theorem walMeta_drop_cons (bs : List w8) (j : Nat) (h : j < bs.length) :
    bs.drop j = bs[j] :: bs.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem walMetaReadVarint.wp_proof : walMetaReadVarint.spec (GF := GF) (hG := hG) := by
  intro b bs dq i V rest Hi Hrd
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  obtain ⟨Hbl, Hpos⟩ := Hlen
  have Hlt : bs.length < 2 ^ 63 := by rw [Hbl]; word
  have Hbn : uint.nat b.len = bs.length := by rw [Hbl]; word
  wp_auto
  ihave HI : (∃ (v k : w64), "v" ∷ v_ptr ↦ v ∗ "k" ∷ k_ptr ↦ k ∗
      "%Hinv" ∷ ⌜uint.nat k ≤ 9 ∧ uint.nat i + uint.nat k ≤ bs.length ∧ uint.nat v < 2 ^ (7 * uint.nat k) ∧
        ∃ w, Wire.readVarintK (uint.nat k) (bs.drop (uint.nat i + uint.nat k)) = some (w, rest) ∧
          V = uint.nat v + 2 ^ (7 * uint.nat k) * w⌝ : IProp GF) $$ [v k]
  · iexists W64 0, W64 0
    iframe
    ipureintro
    refine ⟨by word, by simpa using Hi, by simp, V, by simpa [Wire.readVarint] using Hrd, by simp⟩
  wp_for HI
  obtain ⟨Hk9, Hik, Hv, w, Hw, HV⟩ := Hinv
  wp_if_destruct
  · -- `i + k >= n`: the bytes from `i + k` on are empty, so `readVarintK` fails
    exfalso
    have hend : bs.length ≤ uint.nat i + uint.nat k := by word
    rw [List.drop_eq_nil_of_le hend] at Hw
    simp [Wire.readVarintK] at Hw
  have Hikn : uint.nat (i + k) = uint.nat i + uint.nat k := by word
  have Hin : uint.nat i + uint.nat k < bs.length := by
    rw [← Hikn, ← Hbn]; word
  have Hd := walMeta_drop_cons bs _ Hin
  rw [ite_eq_left (show 0 ≤ sint.Z (i + k) ∧ sint.Z (i + k) < sint.Z b.len by constructor <;> word)]
  wp_apply wp_load_slice_index b (sint.Z (i + k)) bs dq bs[uint.nat i + uint.nat k] (by word) $$ [Hb]
    as Hb
  · iframe; ipureintro
    rw [show (sint.Z (i + k)).toNat = uint.nat i + uint.nat k by word]
    simp
  try wp_auto
  generalize bs[uint.nat i + uint.nat k] = c at Hd
  rw [Hd] at Hw
  have hcl : c.toNat < 256 := c.isLt
  have hcz : (W64 (uint.Z c)).toNat = c.toNat := by
    simp only [W64, uint.Z, BitVec.toNat_ofInt]; omega
  have hcZ : uint.Z (W64 (uint.Z c)) = (c.toNat : Int) := by
    show ((W64 (uint.Z c)).toNat : Int) = _
    rw [hcz]
  have Hrl : (bs.drop (uint.nat i + uint.nat k + 1)).length = bs.length - (uint.nat i + uint.nat k + 1) :=
    List.length_drop
  wp_if_destruct
  · -- `k == 9`: the tenth byte, 0 or 1, adds `c << 63`
    simp only [show uint.nat (W64 9) = 9 from rfl] at Hw Hv HV Hik Hin Hrl ⊢
    simp only [Wire.readVarintK, ite_true] at Hw
    by_cases hc2 : c.toNat < 2
    · rw [ite_eq_left hc2] at Hw
      simp only [Option.some.injEq, Prod.mk.injEq] at Hw
      obtain ⟨rfl, rfl⟩ := Hw
      wp_if_destruct
      · exfalso
        have : uint.Z (W64 2) ≤ uint.Z (W64 (uint.Z c)) := by assumption
        rw [hcZ, show uint.Z (W64 2) = 2 from rfl] at this
        omega
      try wp_auto
      try wp_for_post
      try wp_auto
      have hor := walMeta_or_shift v (W64 (uint.Z c)) 63 Hv (by rw [hcz]; omega)
      have e1 : (v ||| W64 (uint.Z c) <<< W64 63) = W64 (V : Int) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.shiftLeft_eq', show (W64 63).toNat = 63 from rfl, hor, hcz, HV]
        simp only [W64, BitVec.toNat_ofInt, uint.nat]
        omega
      have e2 : i + W64 10 =
          W64 ((bs.length : Int) - ((bs.drop (uint.nat i + 9 + 1)).length : Int)) := by
        apply BitVec.eq_of_toNat_eq
        rw [Hrl, BitVec.toNat_add, show (W64 10).toNat = 10 from rfl]
        have hin := Hin
        simp only [W64, BitVec.toNat_ofInt, uint.nat] at hin Hlt ⊢
        omega
      rw [e1, e2]
      iapply HΦ
      iframe
    · rw [ite_eq_right hc2] at Hw
      cases Hw
  · -- `k < 9`: `v |= (c & 0x7f) << 7k`; it ends at a byte below `0x80`
    have hk9 : uint.nat k ≠ 9 := by intro h; apply Hif; word
    clear Hif
    have hk8 : uint.nat k ≤ 8 := by omega
    have hA : (W64 (uint.Z c) &&& W64 127).toNat = c.toNat % 128 := by
      rw [BitVec.toNat_and, show (W64 127).toNat = 127 from rfl, hcz]
      exact Nat.and_two_pow_sub_one_eq_mod c.toNat 7
    have hs : (W64 7 * k).toNat = 7 * uint.nat k := by word
    have hP : 2 ^ (7 * uint.nat k) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have hor0 := walMeta_or_shift v (W64 (uint.Z c) &&& W64 127) (7 * uint.nat k) Hv (by
      rw [hA]
      have := Nat.mul_le_mul_right (2 ^ (7 * uint.nat k)) (show c.toNat % 128 ≤ 127 by omega)
      omega)
    have hor : (v ||| (W64 (uint.Z c) &&& W64 127) <<< (W64 7 * k)).toNat =
        uint.nat v + c.toNat % 128 * 2 ^ (7 * uint.nat k) := by
      rw [BitVec.shiftLeft_eq', hs, hor0, hA]
    have horN : uint.nat (v ||| (W64 (uint.Z c) &&& W64 127) <<< (W64 7 * k)) =
        uint.nat v + c.toNat % 128 * 2 ^ (7 * uint.nat k) := hor
    simp only [Wire.readVarintK, hk9, ite_false] at Hw
    wp_if_destruct
    · -- `c < 0x80`: the last byte
      have hc : c.toNat < 128 := by
        have : uint.Z (W64 (uint.Z c)) < uint.Z (W64 128) := by assumption
        rw [hcZ, show uint.Z (W64 128) = 128 from rfl] at this
        omega
      rw [ite_eq_left hc] at Hw
      simp only [Option.some.injEq, Prod.mk.injEq] at Hw
      obtain ⟨rfl, rfl⟩ := Hw
      try wp_auto
      try wp_for_post
      try wp_auto
      have e1 : (v ||| (W64 (uint.Z c) &&& W64 127) <<< (W64 7 * k)) = W64 (V : Int) := by
        apply BitVec.eq_of_toNat_eq
        rw [hor, Nat.mod_eq_of_lt hc, HV]
        have := Nat.mul_le_mul_right (2 ^ (7 * uint.nat k)) (show c.toNat ≤ 127 by omega)
        have hv := Hv
        have hp := hP
        rw [Nat.mul_comm (2 ^ _) c.toNat]
        simp only [W64, BitVec.toNat_ofInt, uint.nat] at this hv hp ⊢
        omega
      have e2 : i + k + W64 1 =
          W64 ((bs.length : Int) - ((bs.drop (uint.nat i + uint.nat k + 1)).length : Int)) := by
        rw [Hrl]; word
      rw [e1, e2]
      iapply HΦ
      iframe
    · -- `c ≥ 0x80`: on to byte `k + 1`
      have hc : ¬ c.toNat < 128 := by
        have : ¬ uint.Z (W64 (uint.Z c)) < uint.Z (W64 128) := by assumption
        rw [hcZ, show uint.Z (W64 128) = 128 from rfl] at this
        omega
      rw [ite_eq_right hc] at Hw
      split at Hw
      · cases Hw
      rename_i w' r Hk1
      simp only [Option.some.injEq, Prod.mk.injEq] at Hw
      obtain ⟨rfl, rfl⟩ := Hw
      try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      have hk1 : uint.nat (k + W64 1) = uint.nat k + 1 := by word
      have hP1 : 2 ^ (7 * (uint.nat k + 1)) = 2 ^ (7 * uint.nat k) * 128 := by
        rw [Nat.mul_add, Nat.pow_add]
      have hcm : c.toNat % 128 = c.toNat - 128 := by omega
      rw [hk1, horN, hcm, hP1]
      refine ⟨by omega, by omega, ?_, w', ?_, ?_⟩
      · have := Nat.mul_le_mul_right (2 ^ (7 * uint.nat k)) (show c.toNat - 128 ≤ 127 by omega)
        omega
      · rw [show uint.nat i + (uint.nat k + 1) = uint.nat i + uint.nat k + 1 by omega]
        exact Hk1
      · rw [HV]
        generalize 2 ^ (7 * uint.nat k) = P
        rw [Nat.mul_add, Nat.mul_comm (c.toNat - 128) P, Nat.mul_assoc]
        omega

end proof

end EtcdGrove
end Perennial

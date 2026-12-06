/-
Lean-first (no Rocq counterpart).

# etcdapi: the wire's lemmas (2026-12-06, W2 of `notes/bbolt-etcdapi-proof.md`)

Pure facts about `WireDefs.lean`'s encoders that the proofs of `wire.go`'s `enc`/`dec` methods share:
one byte more of `u64Le` (`enc.u64`'s loop) and of `leToU64` (`dec.u64`'s), the lengths of the
encodings. The two byte lemmas are `remote`'s (`Net/Proof/.../examples/lib/remote/{putU64,getU64}.lean`),
restated here because those are proof modules (import tiers).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf
public import Perennial.Proof.encoding.binary.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open bbolt (Data BktData BoltEnt bktEnts)

/-- A loop counter below `n < 2^63` steps by one. -/
theorem uint_nat_succ_of_lt (i : w64) (n : Nat) (hn : n < 2 ^ 63) (h : uint.nat i < n) :
    uint.nat (i + W64 1) = uint.nat i + 1 := by word

open encoding.binary in
/-- `u64Le x`'s byte `i` is `byte(x >> (8*i))`. -/
theorem u64Le_getElem' (x i : w64) (hi : uint.nat i < 8) :
    (u64Le x)[uint.nat i]? = some (W8 (uint.Z (x >>> (W64 8 * i)))) := by
  obtain ⟨n, hn, rfl⟩ : ∃ n : Nat, n < 8 ∧ i = W64 n := ⟨uint.nat i, hi, by word⟩
  have hn' : uint.nat (W64 n : w64) = n := by word
  rw [hn', u64Le_8]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | omega

/-- One more byte of `u64Le x`. -/
theorem u64Le_take_succ (x i : w64) (hi : uint.nat i < 8) :
    (u64Le x).take (uint.nat i + 1) =
      (u64Le x).take (uint.nat i) ++ [W8 (uint.Z (x >>> (W64 8 * i)))] := by
  rw [List.take_add_one, u64Le_getElem' x i hi]; rfl

theorem combine_append_single' (l : List w8) (v : w8) :
    LittleEndian.combine (l ++ [v]) = LittleEndian.combine l + v.toNat * 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [LittleEndian.combine]
  | cons a l ih =>
    simp only [List.cons_append, LittleEndian.combine, ih, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by omega, Nat.pow_add, Nat.mul_add,
      Nat.add_assoc]
    congr 2
    rw [Nat.mul_comm 256, Nat.mul_assoc]

open encoding.binary in
/-- One more byte of the little-endian decoding: `x | uint64(v) << (8*i)`. -/
theorem leToU64_take_succ' (bs : List w8) (i : w64) (v : w8) (hi : uint.nat i < 8)
    (hv : bs[uint.nat i]? = some v) :
    leToU64 (bs.take (uint.nat i + 1)) =
      leToU64 (bs.take (uint.nat i)) ||| (W64 (uint.Z v) <<< (W64 8 * i)) := by
  have hl : (bs.take (uint.nat i)).length = uint.nat i := by
    have : uint.nat i < bs.length := by
      rcases Nat.lt_or_ge (uint.nat i) bs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hv; cases hv
    simp; omega
  have hc := combine_bound (bs.take (uint.nat i))
  rw [hl] at hc
  have hlt : 2 ^ (8 * uint.nat i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have hv8 := v.isLt
  rw [List.take_add_one, hv, Option.toList_some, leToU64, leToU64Def, leToU64, leToU64Def,
    combine_append_single', hl]
  have hsh : (W64 8 * i).toNat = 8 * uint.nat i := by word
  have hw : (W64 (uint.Z v) : w64) = v.setWidth 64 := by
    simp only [W64, uint.Z, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  apply BitVec.eq_of_toNat_eq
  rw [hw, BitVec.shiftLeft_eq', hsh,
    toNat_or_shl _ v (8 * uint.nat i) (by rw [BitVec.toNat_ofNat]; omega) (by omega)]
  simp only [BitVec.toNat_ofNat]
  have : (v.toNat + 1) * 2 ^ (8 * uint.nat i) ≤ 256 * 2 ^ (8 * uint.nat i) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A slice's length, as the `uint64` the encoders write. -/
theorem w64_len_of_slice {α : Type} (sl : GoSlice) (l : List α)
    (h : l.length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) : (W64 l.length : w64) = sl.len := by
  rw [h.1]; word

/-- A signed loop counter below a slice's length steps by one. -/
theorem sint_nat_succ_of_lt (k n : w64) (h0 : 0 ≤ sint.Z k) (h : sint.Z k < sint.Z n) :
    sint.nat (k + W64 1) = sint.nat k + 1 := by word

theorem sint_succ_le_of_lt (k n : w64) (h0 : 0 ≤ sint.Z k) (h : sint.Z k < sint.Z n) :
    0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ sint.Z n := by word

theorem encEnts_append (a b : List BoltEnt) : encEnts (a ++ b) = encEnts a ++ encEnts b := by
  simp [encEnts]

theorem encEnts_singleton (x : BoltEnt) : encEnts [x] = encStr x.1 ++ encStr x.2 := by
  simp [encEnts]

/-- Decoding an encoded string's header: its 8 bytes are the length. -/
theorem encStr_dec {bs y rest : List w8} (h : bs = encStr y ++ rest) (hb : bs.length < 2 ^ 63) :
    8 ≤ bs.length ∧ leToU64 (bs.take 8) = W64 y.length ∧ bs.drop 8 = y ++ rest ∧
      y.length < 2 ^ 63 := by
  subst h
  have hl : (u64Le (W64 y.length)).length = 8 := by simp [u64Le_length]
  simp only [encStr, encU64, List.append_assoc] at hb ⊢
  refine ⟨by rw [List.length_append, hl]; omega, ?_, ?_, ?_⟩
  · rw [List.take_left' hl, u64Le_to_word]
  · rw [List.drop_left' hl]
  · simp [hl] at hb; omega

/-- What `dec.u64` leaves, as `dec.str`/`dec.pairs`/... use it. -/
theorem u64_dec_facts {bs rest1 : List w8} {n : w64} {ok ok1 : Bool}
    (Hn : if 8 ≤ bs.length then n = leToU64 (bs.take 8) ∧ rest1 = bs.drop 8 ∧ ok1 = ok
      else n = W64 0 ∧ rest1 = bs ∧ ok1 = false) :
    rest1 <:+ bs ∧ (ok1 = true → ok = true) ∧
      (8 ≤ bs.length → n = leToU64 (bs.take 8) ∧ rest1 = bs.drop 8 ∧ ok1 = ok) := by
  split at Hn
  · obtain ⟨h1, rfl, rfl⟩ := Hn
    exact ⟨List.drop_suffix _ _, id, fun _ => ⟨h1, rfl, rfl⟩⟩
  · obtain ⟨_, rfl, rfl⟩ := Hn
    exact ⟨List.suffix_refl _, (fun h => by cases h), (fun h => absurd h (by assumption))⟩

/-- What a decoder of `enc` gives (`dec.str.spec`'s form): the rest a suffix, the flag never set, and on
an encoding the value, the rest and the flag back. -/
def DecStep {α : Type} (enc : α → List w8) (bs : List w8) (ok : Bool) (x : α) (rest' : List w8)
    (ok' : Bool) : Prop :=
  rest' <:+ bs ∧ (ok' = true → ok = true) ∧
    ∀ (y : α) (rest : List w8), bs = enc y ++ rest → x = y ∧ rest' = rest ∧ ok' = ok

theorem byte1_step {bs rest' : List w8} {ok ok' : Bool} {x : w8}
    (H : match bs with
      | b :: t => x = b ∧ rest' = t ∧ ok' = ok
      | [] => x = W8 0 ∧ rest' = [] ∧ ok' = false) : DecStep encByte bs ok x rest' ok' := by
  rcases bs with _ | ⟨b, t⟩
  · obtain ⟨rfl, rfl, rfl⟩ := H
    exact ⟨List.suffix_refl _, (fun h => by cases h), fun y rest h => by simp [encByte] at h⟩
  · obtain ⟨rfl, rfl, rfl⟩ := H
    refine ⟨List.suffix_cons _ _, id, fun y rest h => ?_⟩
    simp only [encByte, List.singleton_append, List.cons.injEq] at h
    exact ⟨h.1, h.2, rfl⟩

theorem u64_step {bs rest1 : List w8} {n : w64} {ok ok1 : Bool}
    (Hn : if 8 ≤ bs.length then n = leToU64 (bs.take 8) ∧ rest1 = bs.drop 8 ∧ ok1 = ok
      else n = W64 0 ∧ rest1 = bs ∧ ok1 = false) : DecStep encU64 bs ok n rest1 ok1 := by
  obtain ⟨hs, ho, h8⟩ := u64_dec_facts Hn
  refine ⟨hs, ho, fun y rest h => ?_⟩
  have hl : (u64Le y).length = 8 := by simp [u64Le_length]
  have hb : 8 ≤ bs.length := by rw [h]; simp only [encU64, List.length_append, hl]; omega
  obtain ⟨h1, h2, h3⟩ := h8 hb
  refine ⟨?_, ?_, h3⟩
  · rw [h1, h, encU64, List.take_left' hl, u64Le_to_word]
  · rw [h2, h, encU64, List.drop_left' hl]

end bbolt_etcdapi
end EtcdGrove
end Perennial

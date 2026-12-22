/-
**base64's decoders undo its unpadded standard encoding** (#81 stage A9, 2026-12-04, for grpc's
`decodeMetadataHeader`): `RawStdEncoding` decodes `rawStdEnc d` to `d`, and so does `StdEncoding` when
`d`'s length is a multiple of 3 (then the text needs no padding): `rawStdDec_rawStdEnc`,
`stdDec_rawStdEnc`; `StdEncoding` decodes its own padded encoding of any length (`stdDec_stdEnc`, #101
item 6), and succeeds exactly on `stdDecOk` text (`stdDec_isSome`); `rawStdEnc_len4` (an unpadded text's length is a multiple of 4 exactly then).
Pure; no axiom, no native evaluation (`bv_decide`), the pieces' arithmetic by their values.
-/
module

public import Proof.encoding.base64.DecodeDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace base64

open _root_.Perennial.encoding.base64

/-! ## `NewEncoding`'s decode map inverts an alphabet without repeats -/

/-- After `i` rounds, the `j`-th symbol (`j < i`) maps to `j`. -/
theorem dmAfter_idx (s : List w8) (hnd : s.Nodup) : ∀ i, i ≤ s.length → ∀ j, j < i →
    (dmAfter s i).getD (s.getD j 0).toNat 0 = W8 (j : Int)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | i + 1, hi, j, hj => by
    rw [dmAfter_succ]
    have hlt : (s.getD i 0).toNat < (dmAfter s i).length := by
      rw [dmAfter_length]; exact (s.getD i 0).isLt
    by_cases e : j = i
    · subst e
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
      rfl
    · have hji : j < i := by omega
      have hne : (s.getD i 0).toNat ≠ (s.getD j 0).toNat := by
        intro h
        have h' : s.getD i 0 = s.getD j 0 := BitVec.eq_of_toNat_eq h
        exact e ((List.Nodup.getD_inj (by omega) (by omega) hnd).1 h').symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
      exact dmAfter_idx s hnd i (by omega) j hji

theorem stdAlphabet_length : stdAlphabet.length = 64 := by decide

theorem stdAlphabet_nodup : stdAlphabet.Nodup := by decide

/-- **A 6-bit piece's symbol decodes to the piece.** -/
theorem symVal_std (x : w8) (hx : x.toNat < 64) :
    symVal stdAlphabet (stdAlphabet.getD x.toNat 0) = x := by
  unfold symVal
  rw [dmAfter_idx stdAlphabet stdAlphabet_nodup 64 (Nat.le_of_eq stdAlphabet_length.symm) x.toNat hx]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofInt 8 (x.toNat : Int)).toNat = x.toNat
  rw [BitVec.toNat_ofInt]; have := x.isLt; omega

theorem std_mem (x : w8) (hx : x.toNat < 64) : stdAlphabet.getD x.toNat 0 ∈ stdAlphabet :=
  getD_mem stdAlphabet stdAlphabet_length x hx

/-! ## The pieces of a group, by their values -/

private theorem rt_shr8 (b : w8) (k : Nat) : (b >>> k).toNat = b.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem rt_and8 (b : w8) (k : Nat) (hk : k ≤ 8) :
    (b &&& BitVec.ofNat 8 (2 ^ k - 1)).toNat = b.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.and_two_pow_sub_one_eq_mod]
  have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
  have := Nat.two_pow_pos k
  omega

private theorem rt_shl8 (x : w8) (k : Nat) : (x <<< k).toNat = x.toNat * 2 ^ k % 256 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem rt_or_add (a b k : Nat) (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt hb a).symm

private theorem rt_mid (b0 b1 : w8) :
    ((b0 &&& 3) <<< 4 ||| b1 >>> 4).toNat = b0.toNat % 4 * 16 + b1.toNat / 16 := by
  have h0 := b0.isLt; have h1 := b1.isLt
  rw [BitVec.toNat_or, rt_shl8, rt_shr8, show (3 : w8) = BitVec.ofNat 8 (2 ^ 2 - 1) from rfl,
    rt_and8 _ 2 (by decide)]
  have e : b0.toNat % 2 ^ 2 * 2 ^ 4 % 256 = b0.toNat % 4 * 2 ^ 4 := by
    simp only [Nat.reducePow]; omega
  rw [e, rt_or_add _ _ 4 (by simp only [Nat.reducePow]; omega)]

private theorem rt_mid' (b0 : w8) : ((b0 &&& 3) <<< 4).toNat = b0.toNat % 4 * 16 := by
  have h0 := b0.isLt
  rw [rt_shl8, show (3 : w8) = BitVec.ofNat 8 (2 ^ 2 - 1) from rfl, rt_and8 _ 2 (by decide)]
  simp only [Nat.reducePow]; omega

private theorem rt_low (b1 b2 : w8) :
    ((b1 &&& 15) <<< 2 ||| b2 >>> 6).toNat = b1.toNat % 16 * 4 + b2.toNat / 64 := by
  have h1 := b1.isLt; have h2 := b2.isLt
  rw [BitVec.toNat_or, rt_shl8, rt_shr8, show (15 : w8) = BitVec.ofNat 8 (2 ^ 4 - 1) from rfl,
    rt_and8 _ 4 (by decide)]
  have e : b1.toNat % 2 ^ 4 * 2 ^ 2 % 256 = b1.toNat % 16 * 2 ^ 2 := by
    simp only [Nat.reducePow]; omega
  rw [e, rt_or_add _ _ 2 (by simp only [Nat.reducePow]; omega)]

private theorem rt_low' (b1 : w8) : ((b1 &&& 15) <<< 2).toNat = b1.toNat % 16 * 4 := by
  have h1 := b1.isLt
  rw [rt_shl8, show (15 : w8) = BitVec.ofNat 8 (2 ^ 4 - 1) from rfl, rt_and8 _ 4 (by decide)]
  simp only [Nat.reducePow]; omega

private theorem rt_last (b2 : w8) : (b2 &&& 63).toNat = b2.toNat % 64 := by
  rw [show (63 : w8) = BitVec.ofNat 8 (2 ^ 6 - 1) from rfl, rt_and8 _ 6 (by decide)]

private theorem rt_byte (b : w8) (n : Nat) (h : n % 256 = b.toNat) : BitVec.ofNat 8 n = b := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact h

/-- A whole group's pieces give its three bytes back. -/
theorem grp3 (b0 b1 b2 : w8) :
    grpBytes (b0 >>> 2) ((b0 &&& 3) <<< 4 ||| b1 >>> 4) ((b1 &&& 15) <<< 2 ||| b2 >>> 6) (b2 &&& 63) =
      [b0, b1, b2] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt
  unfold grpBytes
  rw [rt_shr8, rt_mid, rt_low, rt_last]
  simp only [Nat.reducePow, List.cons.injEq, and_true]
  refine ⟨rt_byte _ _ ?_, rt_byte _ _ ?_, rt_byte _ _ ?_⟩ <;> omega

/-- A final group of two bytes. -/
theorem grp2 (b0 b1 : w8) :
    (grpBytes (b0 >>> 2) ((b0 &&& 3) <<< 4 ||| b1 >>> 4) ((b1 &&& 15) <<< 2) 0).take 2 = [b0, b1] := by
  have h0 := b0.isLt; have h1 := b1.isLt
  unfold grpBytes
  rw [rt_shr8, rt_mid, rt_low']
  simp only [Nat.reducePow, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true,
    show (0 : w8).toNat = 0 from rfl]
  refine ⟨rt_byte _ _ ?_, rt_byte _ _ ?_⟩ <;> omega

/-- A final group of one byte. -/
theorem grp1 (b0 : w8) : (grpBytes (b0 >>> 2) ((b0 &&& 3) <<< 4) 0 0).take 1 = [b0] := by
  have h0 := b0.isLt
  unfold grpBytes
  rw [rt_shr8, rt_mid']
  simp only [Nat.reducePow, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true,
    show (0 : w8).toNat = 0 from rfl]
  exact rt_byte _ _ (by omega)

private theorem lt64_shr (b0 : w8) : (b0 >>> 2).toNat < 64 := by
  rw [rt_shr8]; have := b0.isLt; simp only [Nat.reducePow]; omega
private theorem lt64_mid (b0 b1 : w8) : ((b0 &&& 3) <<< 4 ||| b1 >>> 4).toNat < 64 := by
  rw [rt_mid]; have := b1.isLt; omega
private theorem lt64_mid' (b0 : w8) : ((b0 &&& 3) <<< 4).toNat < 64 := by
  rw [rt_mid']; omega
private theorem lt64_low (b1 b2 : w8) : ((b1 &&& 15) <<< 2 ||| b2 >>> 6).toNat < 64 := by
  rw [rt_low]; have := b2.isLt; omega
private theorem lt64_low' (b1 : w8) : ((b1 &&& 15) <<< 2).toNat < 64 := by
  rw [rt_low']; omega
private theorem lt64_last (b2 : w8) : (b2 &&& 63).toNat < 64 := by
  rw [rt_last]; omega

/-! ## The round trip -/

/-- **Decoding the unpadded standard encoding**, with or without padding expected (with: for a
length that is a multiple of 3, whose encoding has no partial group). -/
theorem b64Dec_rawStdEnc (padded : Bool) :
    ∀ d : List w8, (padded = true → d.length % 3 = 0) →
      b64Dec stdAlphabet padded (b64Enc stdAlphabet none d) = some d
  | b0 :: b1 :: b2 :: rest, h => by
    have ih := b64Dec_rawStdEnc padded rest (fun hp => by have := h hp; simp at this; omega)
    simp only [b64Enc, b64Dec]
    rw [if_pos ⟨std_mem _ (lt64_shr b0), std_mem _ (lt64_mid b0 b1), std_mem _ (lt64_low b1 b2),
      std_mem _ (lt64_last b2)⟩, ih, symVal_std _ (lt64_shr b0), symVal_std _ (lt64_mid b0 b1),
      symVal_std _ (lt64_low b1 b2), symVal_std _ (lt64_last b2), grp3]
    rfl
  | [b0, b1], h => by
    cases padded with
    | true => exact absurd (h rfl) (by simp)
    | false =>
      simp only [b64Enc, Option.toList_none, List.append_nil, b64Dec]
      rw [if_pos ⟨trivial, std_mem _ (lt64_shr b0), std_mem _ (lt64_mid b0 b1),
        std_mem _ (lt64_low' b1)⟩, symVal_std _ (lt64_shr b0), symVal_std _ (lt64_mid b0 b1),
        symVal_std _ (lt64_low' b1), grp2]
  | [b0], h => by
    cases padded with
    | true => exact absurd (h rfl) (by simp)
    | false =>
      simp only [b64Enc, Option.toList_none, List.append_nil, b64Dec]
      rw [if_pos ⟨trivial, std_mem _ (lt64_shr b0), std_mem _ (lt64_mid' b0)⟩,
        symVal_std _ (lt64_shr b0), symVal_std _ (lt64_mid' b0), grp1]
  | [], _ => by simp [b64Enc, b64Dec]

/-- The unpadded standard encoding is made of the alphabet's symbols. -/
theorem rawStdEnc_mem : ∀ (d : List w8), ∀ y ∈ b64Enc stdAlphabet none d, y ∈ stdAlphabet
  | b0 :: b1 :: b2 :: rest, y, hy => by
    simp only [b64Enc, List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | rfl | hy
    · exact std_mem _ (lt64_shr b0)
    · exact std_mem _ (lt64_mid b0 b1)
    · exact std_mem _ (lt64_low b1 b2)
    · exact std_mem _ (lt64_last b2)
    · exact rawStdEnc_mem rest y hy
  | [b0, b1], y, hy => by
    simp only [b64Enc, Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact std_mem _ (lt64_shr b0)
    · exact std_mem _ (lt64_mid b0 b1)
    · exact std_mem _ (lt64_low' b1)
  | [b0], y, hy => by
    simp only [b64Enc, Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | rfl
    · exact std_mem _ (lt64_shr b0)
    · exact std_mem _ (lt64_mid' b0)
  | [], y, hy => by simp [b64Enc] at hy

/-- The unpadded standard encoding has no newline. -/
theorem dropNL_rawStdEnc (d : List w8) : dropNL (rawStdEnc d) = rawStdEnc d := by
  unfold dropNL rawStdEnc
  rw [List.filter_eq_self]
  intro y hy
  have hm := rawStdEnc_mem d y hy
  have e1 : y ≠ W8 10 := fun e => absurd (e ▸ hm) (by decide)
  have e2 : y ≠ W8 13 := fun e => absurd (e ▸ hm) (by decide)
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨e1, e2⟩

/-- An unpadded text's length is a multiple of 4 exactly when its bytes' is of 3. -/
theorem rawStdEnc_len4 : ∀ d : List w8, (rawStdEnc d).length % 4 = 0 → d.length % 3 = 0
  | b0 :: b1 :: b2 :: rest, h => by
    have := rawStdEnc_len4 rest (by unfold rawStdEnc at h ⊢; simp [b64Enc] at h; omega)
    simp; omega
  | [b0, b1], h => by simp [rawStdEnc, b64Enc] at h
  | [b0], h => by simp [rawStdEnc, b64Enc] at h
  | [], _ => rfl

/-- **`RawStdEncoding` decodes `rawStdEnc d` to `d`.** -/
theorem rawStdDec_rawStdEnc (d : List w8) : rawStdDec (rawStdEnc d) = some d := by
  unfold rawStdDec
  rw [dropNL_rawStdEnc]
  exact b64Dec_rawStdEnc false d (by simp)

/-- **`StdEncoding` decodes `rawStdEnc d` to `d`** when `d`'s length is a multiple of 3. -/
theorem stdDec_rawStdEnc (d : List w8) (h : d.length % 3 = 0) : stdDec (rawStdEnc d) = some d := by
  unfold stdDec
  rw [dropNL_rawStdEnc]
  exact b64Dec_rawStdEnc true d (fun _ => h)

/-! ## Padded text -/

theorem pad_not_std : (61 : w8) ∉ stdAlphabet := by decide

/-- **Decoding the padded standard encoding**, of any length. -/
theorem b64Dec_padStdEnc : ∀ d : List w8,
    b64Dec stdAlphabet true (b64Enc stdAlphabet (some 61) d) = some d
  | b0 :: b1 :: b2 :: rest => by
    have ih := b64Dec_padStdEnc rest
    simp only [b64Enc, b64Dec]
    rw [if_pos ⟨std_mem _ (lt64_shr b0), std_mem _ (lt64_mid b0 b1), std_mem _ (lt64_low b1 b2),
      std_mem _ (lt64_last b2)⟩, ih, symVal_std _ (lt64_shr b0), symVal_std _ (lt64_mid b0 b1),
      symVal_std _ (lt64_low b1 b2), symVal_std _ (lt64_last b2), grp3]
    rfl
  | [b0, b1] => by
    simp only [b64Enc, Option.toList_some, List.cons_append, List.nil_append, b64Dec]
    rw [if_neg (fun h => pad_not_std h.2.2.2),
      if_pos ⟨trivial, std_mem _ (lt64_shr b0), std_mem _ (lt64_mid b0 b1), std_mem _ (lt64_low' b1),
        trivial, trivial⟩, symVal_std _ (lt64_shr b0), symVal_std _ (lt64_mid b0 b1),
      symVal_std _ (lt64_low' b1), grp2]
  | [b0] => by
    simp only [b64Enc, Option.toList_some, List.cons_append, List.nil_append, b64Dec]
    rw [if_neg (fun h => pad_not_std h.2.2.2), if_neg (fun h => pad_not_std h.2.2.2.1),
      if_pos ⟨trivial, std_mem _ (lt64_shr b0), std_mem _ (lt64_mid' b0), trivial, trivial, trivial⟩,
      symVal_std _ (lt64_shr b0), symVal_std _ (lt64_mid' b0), grp1]
  | [] => by simp [b64Enc, b64Dec]

/-- **`StdEncoding` decodes what it encodes, to the same bytes.** -/
theorem stdDec_stdEnc [GooseExts] (d : List w8) : stdDec (stdEnc d) = some d := by
  have hb := b64Enc_ok stdAlphabet (by decide) d
  unfold stdDec stdEnc
  rw [dropNL_of_b64Ok _ (by decide) (by decide) _ hb]
  exact b64Dec_padStdEnc d

/-- Padded text decodes exactly when it is well formed (`b64Ok`). -/
theorem b64Dec_isSome (α : List w8) (h61 : (61 : w8) ∉ α) :
    ∀ l : List w8, (b64Dec α true l).isSome ↔ b64Ok α l
  | [] => by simp [b64Dec, b64Ok]
  | [_] => by simp [b64Dec, b64Ok]
  | [_, _] => by simp [b64Dec, b64Ok]
  | [_, _, _] => by simp [b64Dec, b64Ok]
  | [a, b, c, d] => by
    simp only [b64Dec, b64Ok]
    by_cases ha : a ∈ α <;> by_cases hb : b ∈ α <;> by_cases hc : c ∈ α <;> by_cases hd : d ∈ α <;>
      by_cases hc' : c = 61 <;> by_cases hd' : d = 61 <;> simp_all
  | a :: b :: c :: d :: e :: rest => by
    have ih := b64Dec_isSome α h61 (e :: rest)
    rw [b64Dec, b64Ok]
    by_cases h : a ∈ α ∧ b ∈ α ∧ c ∈ α ∧ d ∈ α
    · rw [if_pos h, ← ih]
      cases b64Dec α true (e :: rest) <;> simp [h]
    · rw [if_neg h, if_neg (by simp), if_neg (by simp)]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

/-- `StdEncoding.DecodeString` succeeds exactly on `stdDecOk` text. -/
theorem stdDec_isSome (s : GoString) : (stdDec s).isSome ↔ stdDecOk s :=
  b64Dec_isSome _ pad_not_std _

end base64
end EtcdGrove
end Perennial

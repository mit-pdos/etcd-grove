/-
The vocabulary of `encoding/base64`'s decoder specs with the decoded bytes (#81 group S, 2026-12-03:
grpc's `decodeBinHeader`): an `Encoding` that decodes base64 over its alphabet, with or without
padding (`decOkG`), and the facts about `b64Dec` (`Base.lean`) the decoder's proofs read: a group of
four symbols, the end of the text, and the bytes that make it undecodable. Lean-first.
-/
module

public import Proof.encoding.base64.DecodeDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace base64

open Perennial.encoding.base64 (dropNL)

section enc
variable [GooseExts]

/-- **An `Encoding` that decodes base64 over its alphabet**, padded with `=` or not: `decOk` with the
padding `=` or none (`NoPadding`, `-1`): `StdEncoding`, `RawStdEncoding`. -/
def decOkG (enc : _root_.Perennial.encoding.base64.Encoding) : Prop :=
  enc.encode'.arr.length = 64 ∧ (61 : w8) ∉ enc.encode'.arr ∧
  enc.decodeMap'.arr = dmAfter enc.encode'.arr 64 ∧
  (enc.padChar' = W32 61 ∨ enc.padChar' = W32 (-1)) ∧ enc.strict' = false ∧
  W8 10 ∉ enc.encode'.arr ∧ W8 13 ∉ enc.encode'.arr

/-- Whether an encoding pads (with `=`). -/
def padded (enc : _root_.Perennial.encoding.base64.Encoding) : Bool := decide (enc.padChar' = W32 61)

theorem decOkG_sym {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) (x : w8)
    (hx : x ∈ enc.encode'.arr) : (enc.decodeMap'.arr.getD x.toNat 0).toNat < 64 := by
  obtain ⟨hl, -, hdm, -⟩ := h
  rw [hdm]
  have := (dmAfter_val enc.encode'.arr x 64 (by omega) (by omega)).1
  rw [← hl, List.take_length] at this
  rw [← hl]; exact this hx

theorem decOkG_nonsym {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) (x : w8)
    (hx : x ∉ enc.encode'.arr) : enc.decodeMap'.arr.getD x.toNat 0 = W8 255 := by
  obtain ⟨hl, -, hdm, -⟩ := h
  rw [hdm]
  have := (dmAfter_val enc.encode'.arr x 64 (by omega) (by omega)).2
  rw [← hl] at this ⊢; rw [List.take_length] at this
  exact this hx

theorem decOkG_sym_of_ne {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) (x : w8)
    (hx : enc.decodeMap'.arr.getD x.toNat 0 ≠ W8 255) : x ∈ enc.encode'.arr :=
  Classical.byContradiction fun hn => hx (decOkG_nonsym h x hn)

theorem decOkG_len {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) :
    enc.decodeMap'.arr.length = 256 := by
  rw [h.2.2.1]; exact dmAfter_length _ _

/-- The decode map's entry of a byte is its `symVal`. -/
theorem decOkG_val {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) (x : w8) :
    enc.decodeMap'.arr.getD x.toNat 0 = symVal enc.encode'.arr x := by
  rw [h.2.2.1]; rfl

theorem decOkG_ne10 {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) {x : w8}
    (hx : x ∈ enc.encode'.arr) : x ≠ W8 10 := fun e => h.2.2.2.2.2.1 (e ▸ hx)

theorem decOkG_ne13 {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) {x : w8}
    (hx : x ∈ enc.encode'.arr) : x ≠ W8 13 := fun e => h.2.2.2.2.2.2 (e ▸ hx)

theorem decOkG_symVal_lt {enc : _root_.Perennial.encoding.base64.Encoding} (h : decOkG enc) {x : w8}
    (hx : x ∈ enc.encode'.arr) : (symVal enc.encode'.arr x).toNat < 64 := by
  rw [← decOkG_val h]; exact decOkG_sym h x hx

/-- **`DecodeString`'s error** (#81 stage A7, 2026-12-04): `nil`, or a `CorruptInputError` (an
`int64`, the offset of the byte that fails), the only error `decodeQuantum`, `Decode` and
`DecodeString` return. -/
def corruptOrNil [GoGlobalContext] (err : GoInterface) : Prop :=
  err = GoInterface.nil ∨
    ∃ n : w64, err = interface.mkOk _root_.Perennial.encoding.base64.CorruptInputError.ty #n

end enc

/-- Closes `corruptOrNil` of a literal error (`nil`, or a converted `CorruptInputError`). -/
macro "corrupt_tac" : tactic => `(tactic| (first
  | exact Or.inl rfl
  | exact Or.inr ⟨_, rfl⟩
  | (unfold EtcdGrove.base64.corruptOrNil; first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)))

/-! ### `decodeQuantum`'s buffer -/

/-- `decodeQuantum`'s `dbuf` after reading the symbols `pre` (at most four): their values, then
zeros. -/
def dbufOf (α pre : List w8) : List w8 := pre.map (symVal α) ++ List.replicate (4 - pre.length) 0

theorem dbufOf_length (α pre : List w8) (h : pre.length ≤ 4) : (dbufOf α pre).length = 4 := by
  simp [dbufOf]; omega

theorem dbufOf_snoc (α pre : List w8) (x : w8) (h : pre.length < 4) :
    (dbufOf α pre).set pre.length (symVal α x) = dbufOf α (pre ++ [x]) := by
  unfold dbufOf
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_map, Nat.sub_self, List.map_append, List.map_cons, List.map_nil,
    List.length_append, List.length_cons, List.length_nil, List.append_assoc]
  obtain ⟨k, hk⟩ : ∃ k, 4 - pre.length = k + 1 := ⟨4 - pre.length - 1, by omega⟩
  rw [hk, show 4 - (pre.length + (0 + 1)) = k by omega]
  simp [List.replicate_succ]

/-- The bytes a quantum of the symbols `pre` gives: `grpBytes` of the buffer, as many as
`pre.length - 1`. -/
def quantOut (α pre : List w8) : List w8 :=
  (grpBytes ((dbufOf α pre).getD 0 0) ((dbufOf α pre).getD 1 0) ((dbufOf α pre).getD 2 0)
    ((dbufOf α pre).getD 3 0)).take (pre.length - 1)

/-! ### `b64Dec` -/

section dec
variable (α : List w8) (p : Bool)

theorem b64Dec_nil : b64Dec α p [] = some [] := by simp [b64Dec]

omit α p in
theorem map_nil_append (o : Option (List w8)) : (fun r => ([] : List w8) ++ r) <$> o = o := by
  cases o <;> rfl

theorem b64Dec_cons4 {a b c d : w8} (t : List w8) (ha : a ∈ α) (hb : b ∈ α) (hc : c ∈ α)
    (hd : d ∈ α) :
    b64Dec α p (a :: b :: c :: d :: t) =
      (fun r => grpBytes (symVal α a) (symVal α b) (symVal α c) (symVal α d) ++ r) <$> b64Dec α p t := by
  simp [b64Dec, ha, hb, hc, hd]

/-- Four symbols: the quantum's bytes, then the rest's. -/
theorem b64Dec_four (pre t : List w8) (hp : ∀ x ∈ pre, x ∈ α) (hl : pre.length = 4) :
    b64Dec α p (pre ++ t) = (fun r => quantOut α pre ++ r) <$> b64Dec α p t := by
  match pre, hl with
  | [a, b, c, d], _ =>
    simp only [List.cons_append, List.nil_append]
    rw [b64Dec_cons4 α p t (hp a (by simp)) (hp b (by simp)) (hp c (by simp)) (hp d (by simp))]
    simp [quantOut, dbufOf, grpBytes]

/-- Padding `==` after two symbols, at the end. -/
theorem b64Dec_pad2 (pre : List w8) (hp : ∀ x ∈ pre, x ∈ α) (hl : pre.length = 2)
    (h61 : (61 : w8) ∉ α) : b64Dec α true (pre ++ [61, 61]) = some (quantOut α pre) := by
  match pre, hl with
  | [a, b], _ =>
    have ha := hp a (by simp); have hb := hp b (by simp)
    have h61' : (61#8 : w8) ∉ α := h61
    simp [b64Dec, quantOut, dbufOf, ha, hb, h61']

/-- Padding `=` after three symbols, at the end. -/
theorem b64Dec_pad1 (pre : List w8) (hp : ∀ x ∈ pre, x ∈ α) (hl : pre.length = 3)
    (h61 : (61 : w8) ∉ α) : b64Dec α true (pre ++ [61]) = some (quantOut α pre) := by
  match pre, hl with
  | [a, b, c], _ =>
    have ha := hp a (by simp); have hb := hp b (by simp); have hc := hp c (by simp)
    have h61' : (61#8 : w8) ∉ α := h61
    simp [b64Dec, quantOut, dbufOf, ha, hb, hc, h61']

/-- Without padding, two or three symbols at the end. -/
theorem b64Dec_rawEnd (pre : List w8) (hp : ∀ x ∈ pre, x ∈ α) (hl : pre.length = 2 ∨ pre.length = 3) :
    b64Dec α false pre = some (quantOut α pre) := by
  rcases hl with hl | hl
  · match pre, hl with
    | [a, b], _ =>
      have ha := hp a (by simp); have hb := hp b (by simp)
      simp [b64Dec, quantOut, dbufOf, ha, hb]
  · match pre, hl with
    | [a, b, c], _ =>
      have ha := hp a (by simp); have hb := hp b (by simp); have hc := hp c (by simp)
      simp [b64Dec, quantOut, dbufOf, ha, hb, hc]

/-- The text ends inside a group: with padding, or after one symbol, not decodable. -/
theorem b64Dec_short (pre : List w8) (h1 : 1 ≤ pre.length) (h3 : pre.length < 4)
    (h : p = true ∨ pre.length = 1) : b64Dec α p pre = none := by
  match pre, h1, h3 with
  | [a], _, _ => simp [b64Dec]
  | [a, b], _, _ =>
    rcases h with rfl | h
    · simp [b64Dec]
    · simp at h
  | [a, b, c], _, _ =>
    rcases h with rfl | h
    · simp [b64Dec]
    · simp at h

/-- A byte that is not a symbol after fewer than four symbols, other than `=` after two or three
(with padding): not decodable. -/
theorem b64Dec_bad (h61 : (61 : w8) ∉ α) (pre rest : List w8) (x : w8) (hp : ∀ y ∈ pre, y ∈ α)
    (hl : pre.length < 4) (hx : x ∉ α) (hpad : x ≠ 61 ∨ p = false ∨ pre.length < 2) :
    b64Dec α p (pre ++ x :: rest) = none := by
  match pre, hl with
  | [], _ =>
    match rest with
    | [] => simp [b64Dec]
    | [b] => simp [b64Dec, hx]
    | [b, c] => simp [b64Dec, hx]
    | b :: c :: d :: r => simp [b64Dec, hx]
  | [a], _ =>
    match rest with
    | [] => simp [b64Dec, hx]
    | [c] => simp [b64Dec, hx]
    | c :: d :: r => simp [b64Dec, hx]
  | [a, b], _ =>
    cases p
    · match rest with
      | [] => simp [b64Dec, hx]
      | d :: r => simp [b64Dec, hx]
    · have hx61 : x ≠ 61#8 := by
        rcases hpad with h | h | h
        · exact h
        · cases h
        · simp at h
      match rest with
      | [] => simp [b64Dec, hx]
      | d :: r => simp [b64Dec, hx, hx61]
  | [a, b, c], _ =>
    have hc : c ∈ α := hp c (by simp)
    have hc61 : c ≠ 61#8 := by rintro rfl; exact h61 hc
    cases p
    · simp [b64Dec, hx, hc61]
    · have hx61 : x ≠ 61#8 := by
        rcases hpad with h | h | h
        · exact h
        · cases h
        · simp at h
      simp [b64Dec, hx, hc61, hx61]

/-- `=` after two symbols, not followed by exactly `=`: not decodable. -/
theorem b64Dec_pad2_bad (h61 : (61 : w8) ∉ α) (pre rest : List w8) (hp : ∀ y ∈ pre, y ∈ α)
    (hl : pre.length = 2) (hr : rest ≠ [61]) : b64Dec α p (pre ++ 61 :: rest) = none := by
  have h61' : (61#8 : w8) ∉ α := h61
  match pre, hl with
  | [a, b], _ =>
    match rest with
    | [] => cases p <;> simp [b64Dec, h61']
    | d :: r =>
      have : ¬ (d = 61#8 ∧ r = []) := by rintro ⟨rfl, rfl⟩; exact hr rfl
      by_cases hd : d = 61#8
      · have hr' : r ≠ [] := fun h => this ⟨hd, h⟩
        simp [b64Dec, h61', hr']
      · simp [b64Dec, h61', hd]

/-- `=` after three symbols, not at the end: not decodable. -/
theorem b64Dec_pad3_bad (h61 : (61 : w8) ∉ α) (pre rest : List w8) (hp : ∀ y ∈ pre, y ∈ α)
    (hl : pre.length = 3) (hr : rest ≠ []) : b64Dec α p (pre ++ 61 :: rest) = none := by
  have h61' : (61#8 : w8) ∉ α := h61
  match pre, hl with
  | [a, b, c], _ =>
    have hc : c ∈ α := hp c (by simp)
    have hc61 : c ≠ 61#8 := by rintro rfl; exact h61 hc
    simp [b64Dec, h61', hc61, hr]

end dec

/-! ### Lengths -/

theorem decLen_add (pc : w32) (a b : Nat) : decLen pc a + decLen pc b ≤ decLen pc (a + b) := by
  unfold decLen; split <;> omega

theorem decLen_mono (pc : w32) (a b : Nat) (h : a ≤ b) : decLen pc a ≤ decLen pc b := by
  unfold decLen; split <;> omega

/-! ### The assembled words (`assemble32`, `assemble64`) -/

/-- Digits below 64 have an OR below 64, not `0xff`. -/
theorem assemble_or_ff {x : w8} (h : x = W8 255) (hx : x.toNat < 64) : False := by
  subst h; exact absurd hx (by decide)

/-- An OR of a multiple of `2^(k+6)` and a 6-bit value shifted by `k` is their sum. -/
theorem or_step (P x k : Nat) (hx : x < 64) :
    (P * 2 ^ (k + 6)) ||| (x * 2 ^ k) = (P * 2 ^ 6 + x) * 2 ^ k := by
  have h1 : P * 2 ^ (k + 6) = (2 ^ 6 * P) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.pow_add]; rw [Nat.mul_comm (2 ^ 6) P, Nat.mul_assoc, Nat.mul_comm (2 ^ k)]
  have h2 : x * 2 ^ k = x <<< k := (Nat.shiftLeft_eq _ _).symm
  rw [h1, h2, ← Nat.shiftLeft_or_distrib, ← Nat.two_pow_add_eq_or_of_lt (by omega : x < 2 ^ 6),
    Nat.shiftLeft_eq, Nat.mul_comm (2 ^ 6) P]

theorem w32_byte_toNat (n : w8) : (W32 (uint.Z n)).toNat = n.toNat := by
  have := n.isLt; word

theorem w64_byte_toNat (n : w8) : (W64 (uint.Z n)).toNat = n.toNat := by
  have := n.isLt; word

theorem or_step' (P x k m : Nat) (hm : m = k + 6) (hx : x < 64) :
    (P * 2 ^ m) ||| (x * 2 ^ k) = (P * 2 ^ 6 + x) * 2 ^ k := by
  subst hm; exact or_step P x k hx

/-- `assemble32`'s word, for digits below 64. -/
theorem assemble32_eq (n1 n2 n3 n4 : w8) (h1 : n1.toNat < 64) (h2 : n2.toNat < 64)
    (h3 : n3.toNat < 64) (h4 : n4.toNat < 64) :
    W32 (uint.Z n1) <<< W64 26 ||| W32 (uint.Z n2) <<< W64 20 ||| W32 (uint.Z n3) <<< W64 14 |||
        W32 (uint.Z n4) <<< W64 8 =
      BitVec.ofNat 32
        ((n1.toNat * 2 ^ 18 + n2.toNat * 2 ^ 12 + n3.toNat * 2 ^ 6 + n4.toNat) * 2 ^ 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, w32_byte_toNat,
    BitVec.toNat_ofNat]
  have e26 : (W64 26 : w64).toNat = 26 := rfl
  have e20 : (W64 20 : w64).toNat = 20 := rfl
  have e14 : (W64 14 : w64).toNat = 14 := rfl
  have e8 : (W64 8 : w64).toNat = 8 := rfl
  rw [e26, e20, e14, e8]
  simp only [Nat.shiftLeft_eq]
  generalize hA1 : n1.toNat = a1 at *
  generalize hA2 : n2.toNat = a2 at *
  generalize hA3 : n3.toNat = a3 at *
  generalize hA4 : n4.toNat = a4 at *
  rw [Nat.mod_eq_of_lt (a := a1 * 2 ^ 26) (by omega), Nat.mod_eq_of_lt (a := a2 * 2 ^ 20) (by omega),
    Nat.mod_eq_of_lt (a := a3 * 2 ^ 14) (by omega), Nat.mod_eq_of_lt (a := a4 * 2 ^ 8) (by omega)]
  rw [or_step' a1 a2 20 26 rfl h2, or_step' _ a3 14 20 rfl h3, or_step' _ a4 8 14 rfl h4]
  omega

/-- `assemble64`'s word, for digits below 64. -/
theorem assemble64_eq (n1 n2 n3 n4 n5 n6 n7 n8 : w8) (h1 : n1.toNat < 64) (h2 : n2.toNat < 64)
    (h3 : n3.toNat < 64) (h4 : n4.toNat < 64) (h5 : n5.toNat < 64) (h6 : n6.toNat < 64)
    (h7 : n7.toNat < 64) (h8 : n8.toNat < 64) :
    W64 (uint.Z n1) <<< W64 58 ||| W64 (uint.Z n2) <<< W64 52 ||| W64 (uint.Z n3) <<< W64 46 |||
        W64 (uint.Z n4) <<< W64 40 ||| W64 (uint.Z n5) <<< W64 34 ||| W64 (uint.Z n6) <<< W64 28 |||
        W64 (uint.Z n7) <<< W64 22 ||| W64 (uint.Z n8) <<< W64 16 =
      BitVec.ofNat 64
        ((n1.toNat * 2 ^ 42 + n2.toNat * 2 ^ 36 + n3.toNat * 2 ^ 30 + n4.toNat * 2 ^ 24 +
          n5.toNat * 2 ^ 18 + n6.toNat * 2 ^ 12 + n7.toNat * 2 ^ 6 + n8.toNat) * 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, w64_byte_toNat,
    BitVec.toNat_ofNat]
  have e58 : (W64 58 : w64).toNat = 58 := rfl
  have e52 : (W64 52 : w64).toNat = 52 := rfl
  have e46 : (W64 46 : w64).toNat = 46 := rfl
  have e40 : (W64 40 : w64).toNat = 40 := rfl
  have e34 : (W64 34 : w64).toNat = 34 := rfl
  have e28 : (W64 28 : w64).toNat = 28 := rfl
  have e22 : (W64 22 : w64).toNat = 22 := rfl
  have e16 : (W64 16 : w64).toNat = 16 := rfl
  rw [e58, e52, e46, e40, e34, e28, e22, e16]
  simp only [Nat.shiftLeft_eq]
  generalize hA1 : n1.toNat = a1 at *
  generalize hA2 : n2.toNat = a2 at *
  generalize hA3 : n3.toNat = a3 at *
  generalize hA4 : n4.toNat = a4 at *
  generalize hA5 : n5.toNat = a5 at *
  generalize hA6 : n6.toNat = a6 at *
  generalize hA7 : n7.toNat = a7 at *
  generalize hA8 : n8.toNat = a8 at *
  rw [Nat.mod_eq_of_lt (a := a1 * 2 ^ 58) (by omega), Nat.mod_eq_of_lt (a := a2 * 2 ^ 52) (by omega),
    Nat.mod_eq_of_lt (a := a3 * 2 ^ 46) (by omega), Nat.mod_eq_of_lt (a := a4 * 2 ^ 40) (by omega),
    Nat.mod_eq_of_lt (a := a5 * 2 ^ 34) (by omega), Nat.mod_eq_of_lt (a := a6 * 2 ^ 28) (by omega),
    Nat.mod_eq_of_lt (a := a7 * 2 ^ 22) (by omega), Nat.mod_eq_of_lt (a := a8 * 2 ^ 16) (by omega)]
  rw [or_step' a1 a2 52 58 rfl h2, or_step' _ a3 46 52 rfl h3, or_step' _ a4 40 46 rfl h4,
    or_step' _ a5 34 40 rfl h5, or_step' _ a6 28 34 rfl h6, or_step' _ a7 22 28 rfl h7,
    or_step' _ a8 16 22 rfl h8]
  omega

end base64
end EtcdGrove
end Perennial

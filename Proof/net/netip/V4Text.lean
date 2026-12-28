/-
An IPv4 address as its four bytes (`V4`), its canonical text (`V4.text`, what `netip.Addr.AppendTo` appends), its
16-byte form (`V4.in6`) and `netip.Addr`'s low word of it (`V4.lo`). Pure.
-/
module
public import Proof.net.netip.Ipv4Text
public import Perennial.Std.Word.LittleEndian
public import Perennial.Proof.encoding.binary.Base

@[expose] public section
namespace Perennial
namespace net.netip
open EtcdGrove.netutil

/-! ## The decimal text of a byte -/

/-- The decimal digits of `n < 1000`, without leading zeros. -/
def decN (n : Nat) : GoString :=
  (if 100 ≤ n then [W8 (48 + (n / 100 : Nat))] else []) ++ (if 10 ≤ n then [W8 (48 + (n / 10 % 10 : Nat))] else []) ++
    [W8 (48 + (n % 10 : Nat))]

/-- The canonical decimal text of a byte (`netip.appendDecimal`). -/
def dec (b : w8) : GoString := decN b.toNat

example : dec (W8 0) = go!"0" := by decide
example : dec (W8 10) = go!"10" := by decide
example : dec (W8 205) = go!"205" := by decide

theorem w8_eq {c : w8} {n : Nat} (h : c.toNat = 48 + n) (hn : n < 10) : c = W8 (48 + (n : Nat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [h]
  simp only [W8, BitVec.toNat_ofInt]
  omega

theorem decNat_digitsVal {x : GoString} {n : Nat} (h : Net.decNat x = some n) : Net.digitsVal x 0 = some n := by
  match x, h with
  | [_], h => exact h
  | _ :: _ :: _, h => simp only [Net.decNat] at h ⊢; split at h; cases h; exact h

/-- A canonical decimal octet is the text of its value. -/
theorem octet_dec {x : GoString} {v : Nat} (h : ipv4Octet x) (hv : Net.digitsVal x 0 = some v) :
    x = decN v ∧ v ≤ 255 := by
  unfold ipv4Octet at h
  split at h
  case h_2 => exact h.elim
  rename_i n hn
  have hd := decNat_digitsVal hn
  rw [hv] at hd
  cases hd
  refine ⟨?_, h⟩
  have dig : ∀ (c : w8), Net.isDigit c = true → 48 ≤ c.toNat ∧ c.toNat ≤ 57 := fun c hc => by
    simpa only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] using hc
  match x, hn, hv with
  | [a], _, hv =>
    simp only [Net.digitsVal] at hv
    split at hv
    · rename_i ha
      have := dig a ha
      simp only [Option.some.injEq] at hv
      unfold decN
      rw [if_neg (by omega), if_neg (by omega), w8_eq (c := a) (n := v % 10) (by omega) (by omega)]
      rfl
    · cases hv
  | [a, b], hn, hv =>
    simp only [Net.decNat] at hn
    split at hn
    · cases hn
    rename_i ha0
    simp only [Net.digitsVal] at hv
    split at hv
    · rename_i ha
      split at hv
      · rename_i hb
        have := dig a ha
        have := dig b hb
        simp only [Option.some.injEq] at hv
        unfold decN
        rw [if_neg (by omega), if_pos (by omega), w8_eq (c := a) (n := v / 10 % 10) (by omega) (by omega),
          w8_eq (c := b) (n := v % 10) (by omega) (by omega)]
        rfl
      · cases hv
    · cases hv
  | [a, b, c], hn, hv =>
    simp only [Net.decNat] at hn
    split at hn
    · cases hn
    rename_i ha0
    simp only [Net.digitsVal] at hv
    split at hv
    · rename_i ha
      split at hv
      · rename_i hb
        split at hv
        · rename_i hc
          have := dig a ha
          have := dig b hb
          have := dig c hc
          simp only [Option.some.injEq] at hv
          unfold decN
          rw [if_pos (by omega), if_pos (by omega), w8_eq (c := a) (n := v / 100) (by omega) (by omega),
            w8_eq (c := b) (n := v / 10 % 10) (by omega) (by omega), w8_eq (c := c) (n := v % 10) (by omega) (by omega)]
          rfl
        · cases hv
      · cases hv
    · cases hv
  | a :: b :: c :: d :: t, hn, hv =>
    exfalso
    simp only [Net.decNat] at hn
    split at hn
    · cases hn
    rename_i ha0
    simp only [Net.digitsVal] at hv
    split at hv
    · rename_i ha
      split at hv
      · split at hv
        · split at hv
          · have := dig a ha
            have := digitsVal_mono _ _ _ hv
            omega
          · cases hv
        · cases hv
      · cases hv
    · cases hv

/-- The octet scanned when a `.` comes, and when the text ends, is an octet. -/
theorem scan_cur_dot {cur rest : GoString} {c : w8} {pos : Nat} (h : scanOk cur (c :: rest) pos)
    (hc : c.toNat = 46) : ipv4Octet cur.reverse := by
  unfold scanOk at h
  simp only [Net.splitBy] at h
  rw [ite_eq_left (show c.toNat = (46 : w8).toNat from hc)] at h
  exact h.2 _ List.mem_cons_self

theorem scan_cur_end {cur : GoString} {pos : Nat} (h : scanOk cur [] pos) : ipv4Octet cur.reverse :=
  h.2 _ (by simp [Net.splitBy])

theorem w8_toNat {v : Nat} (h : v ≤ 255) : (W8 (v : Int)).toNat = v := by
  simp only [W8, BitVec.toNat_ofInt]; omega

theorem w8_of_w64 {v : Nat} (h : v ≤ 255) : W8 (sint.Z (W64 (v : Int))) = W8 (v : Int) := by
  rw [show sint.Z (W64 (v : Int)) = (v : Int) by word]

/-! ## The four bytes -/

/-- An IPv4 address: its four bytes. -/
structure V4 where
  b0 : w8
  b1 : w8
  b2 : w8
  b3 : w8

/-- The 4-byte form. -/
def V4.bytes (b : V4) : List w8 := [b.b0, b.b1, b.b2, b.b3]
/-- The canonical text `b0.b1.b2.b3`. -/
def V4.text (b : V4) : GoString := dec b.b0 ++ W8 46 :: (dec b.b1 ++ W8 46 :: (dec b.b2 ++ W8 46 :: dec b.b3))
/-- The 16-byte form `::ffff:b0.b1.b2.b3` (`net.IP`, `netip.Addr.As16`). -/
def V4.in6 (b : V4) : List w8 := List.replicate 10 (W8 0) ++ [W8 255, W8 255] ++ b.bytes
/-- The low word of `netip.Addr`'s 128 bits. -/
def V4.lo (b : V4) : w64 :=
  W64 ((281470681743360 + b.b0.toNat * 2 ^ 24 + b.b1.toNat * 2 ^ 16 + b.b2.toNat * 2 ^ 8 + b.b3.toNat : Nat) : Int)

theorem V4.bytes_length (b : V4) : b.bytes.length = 4 := rfl
theorem V4.in6_length (b : V4) : b.in6.length = 16 := by simp [V4.in6, V4.bytes]

theorem V4.of_bytes {l : List w8} (h : l.length = 4) : ∃ b : V4, l = b.bytes := by
  match l, h with
  | [b0, b1, b2, b3], _ => exact ⟨⟨b0, b1, b2, b3⟩, rfl⟩

/-- The fields already scanned, each with its `.`. -/
def fieldsText (l : List w8) : GoString := l.flatMap (fun b => dec b ++ [W8 46])

theorem fieldsText_text (b : V4) : b.text = fieldsText (b.bytes.take 3) ++ dec b.b3 := by
  simp [V4.text, V4.bytes, fieldsText]

theorem fieldsText_set (l : List w8) (p : Nat) (v : w8) (h : p < l.length) :
    fieldsText ((l.set p v).take (p + 1)) = fieldsText (l.take p) ++ dec v ++ [W8 46] := by
  have : (l.set p v).take (p + 1) = l.take p ++ [v] := by
    rw [List.take_add_one, List.getElem?_set_self h, List.take_set_of_le (Nat.le_refl p)]
    rfl
  rw [this]
  simp [fieldsText]

theorem V4.lo_toNat (b : V4) : b.lo.toNat =
    281470681743360 + b.b0.toNat * 2 ^ 24 + b.b1.toNat * 2 ^ 16 + b.b2.toNat * 2 ^ 8 + b.b3.toNat := by
  have := b.b0.isLt; have := b.b1.isLt; have := b.b2.isLt; have := b.b3.isLt
  simp only [V4.lo, W64, BitVec.toNat_ofInt]
  omega

theorem or_low (x y : w64) (k a : Nat) (hx : x.toNat = 2 ^ k * a) (hy : y.toNat < 2 ^ k) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_or, hx, ← Nat.two_pow_add_eq_or_of_lt hy]

theorem zext_shl (b : w8) (k : Nat) (hk : k ≤ 56) : (W64 (uint.Z b) <<< W64 (k : Int)).toNat = b.toNat * 2 ^ k := by
  have h1 : (W64 (uint.Z b)).toNat = b.toNat := by
    have := b.isLt
    simp only [W64, uint.Z, BitVec.toNat_ofInt]; omega
  have h2 : (W64 (k : Int)).toNat = k := by simp only [W64, BitVec.toNat_ofInt]; omega
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, h1, h2, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  calc b.toNat * 2 ^ k < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right b.isLt (Nat.two_pow_pos k)
    _ = 2 ^ (8 + k) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)

/-- `AddrFrom4`'s low word. -/
theorem V4.lo_or (b : V4) :
    (W64 281470681743360 ||| (W64 (uint.Z b.b0) <<< W64 24) ||| (W64 (uint.Z b.b1) <<< W64 16) |||
      (W64 (uint.Z b.b2) <<< W64 8) ||| W64 (uint.Z b.b3)) = b.lo := by
  have h0 := b.b0.isLt; have h1 := b.b1.isLt; have h2 := b.b2.isLt; have h3 := b.b3.isLt
  have e0 := zext_shl b.b0 24 (by decide)
  have e1 := zext_shl b.b1 16 (by decide)
  have e2 := zext_shl b.b2 8 (by decide)
  simp only [Int.cast_ofNat_Int] at e0 e1 e2
  have e3 : (W64 (uint.Z b.b3)).toNat = b.b3.toNat := by
    simp only [W64, uint.Z, BitVec.toNat_ofInt]; omega
  have ec : (W64 281470681743360).toNat = 281470681743360 := by decide
  have s0 := or_low (W64 281470681743360) (W64 (uint.Z b.b0) <<< W64 24) 32 65535 (by rw [ec]) (by rw [e0]; omega)
  have s1 := or_low _ (W64 (uint.Z b.b1) <<< W64 16) 24 (65535 * 256 + b.b0.toNat) (by rw [s0, ec, e0]; omega) (by rw [e1]; omega)
  have s2 := or_low _ (W64 (uint.Z b.b2) <<< W64 8) 16 ((65535 * 256 + b.b0.toNat) * 256 + b.b1.toNat)
    (by rw [s1, s0, ec, e0, e1]; omega) (by rw [e2]; omega)
  have s3 := or_low _ (W64 (uint.Z b.b3)) 8 (((65535 * 256 + b.b0.toNat) * 256 + b.b1.toNat) * 256 + b.b2.toNat)
    (by rw [s2, s1, s0, ec, e0, e1, e2]; omega) (by rw [e3]; omega)
  apply BitVec.eq_of_toNat_eq
  rw [s3, s2, s1, s0, ec, e0, e1, e2, e3, V4.lo_toNat]

theorem lo_shr (x : w64) (k : Nat) (hk : k < 64) :
    (W8 (uint.Z (x >>> W64 (k : Int)))).toNat = x.toNat / 2 ^ k % 256 := by
  have h2 : (W64 (k : Int)).toNat = k := by simp only [W64, BitVec.toNat_ofInt]; omega
  simp only [W8, uint.Z, BitVec.toNat_ofInt]
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow]
  omega

/-- The bytes `netip.Addr.v4` reads. -/
theorem V4.lo_bytes (b : V4) :
    W8 (uint.Z (b.lo >>> W64 24)) = b.b0 ∧ W8 (uint.Z (b.lo >>> W64 16)) = b.b1 ∧
    W8 (uint.Z (b.lo >>> W64 8)) = b.b2 ∧ W8 (uint.Z (b.lo >>> W64 0)) = b.b3 := by
  have h0 := b.b0.isLt; have h1 := b.b1.isLt; have h2 := b.b2.isLt; have h3 := b.b3.isLt
  have s0 := lo_shr b.lo 24 (by decide)
  have s1 := lo_shr b.lo 16 (by decide)
  have s2 := lo_shr b.lo 8 (by decide)
  have s3 := lo_shr b.lo 0 (by decide)
  simp only [Int.cast_ofNat_Int] at s0 s1 s2 s3
  have hl := V4.lo_toNat b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [s0, hl]; omega
  · rw [s1, hl]; omega
  · rw [s2, hl]; omega
  · rw [s3, hl]; omega

/-- `As16`'s bytes. -/
theorem V4.in6_u64 (b : V4) : (u64Le (W64 0)).reverse ++ (u64Le b.lo).reverse = b.in6 := by
  have h0 := b.b0.isLt; have h1 := b.b1.isLt; have h2 := b.b2.isLt; have h3 := b.b3.isLt
  have hl := V4.lo_toNat b
  obtain ⟨e0, e1, e2, -⟩ := V4.lo_bytes b
  have e3 : W8 (uint.Z b.lo) = b.b3 := by
    apply BitVec.eq_of_toNat_eq
    simp only [W8, uint.Z, BitVec.toNat_ofInt]
    omega
  have s4 := lo_shr b.lo 32 (by decide)
  have s5 := lo_shr b.lo 40 (by decide)
  have s6 := lo_shr b.lo 48 (by decide)
  have s7 := lo_shr b.lo 56 (by decide)
  simp only [Int.cast_ofNat_Int] at s4 s5 s6 s7
  have e4 : W8 (uint.Z (b.lo >>> W64 32)) = W8 255 := BitVec.eq_of_toNat_eq (by rw [s4, hl, show (W8 255).toNat = 255 from rfl]; omega)
  have e5 : W8 (uint.Z (b.lo >>> W64 40)) = W8 255 := BitVec.eq_of_toNat_eq (by rw [s5, hl, show (W8 255).toNat = 255 from rfl]; omega)
  have e6 : W8 (uint.Z (b.lo >>> W64 48)) = W8 0 := BitVec.eq_of_toNat_eq (by rw [s6, hl, show (W8 0).toNat = 0 from rfl]; omega)
  have e7 : W8 (uint.Z (b.lo >>> W64 56)) = W8 0 := BitVec.eq_of_toNat_eq (by rw [s7, hl, show (W8 0).toNat = 0 from rfl]; omega)
  rw [u64Le_0, encoding.binary.u64Le_8, e0, e1, e2, e3, e4, e5, e6, e7]
  rfl

/-- `digits[i]`, for the digit string `appendDecimal` indexes. -/
theorem digits_get (i : w8) (n : Nat) (h : i.toNat = n) (hn : n < 10) :
    (if 0 ≤ sint.Z (W64 (uint.Z i)) then (go!"0123456789abcdef")[sint.nat (W64 (uint.Z i))]?
      else none) = some (W8 (48 + (n : Nat))) := by
  have h1 : 0 ≤ sint.Z (W64 (uint.Z i)) := by word
  have h2 : sint.nat (W64 (uint.Z i)) = n := by word
  rw [ite_eq_left h1, h2]
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end net.netip
end Perennial

/-
**Reading the wire format, as the decoder's code does** (#37 stage S3c): facts about `Wire.lean`'s
reader (`readVarint`, `readTag`, `readLen`, `readFixed`, `skip`, `decodeLoop`) that the proofs of
`pbcodec`'s `Consume*`/`SkipField` and of the generated `PbModelDecode` methods read off the loops
of the code, all theorems over `Wire.lean`'s definitions (whose meaning they do not change):

- what each reader leaves is a suffix of its input (`*_suffix`), and the fuel of `skip` and
  `decodeLoop` does not matter once it is above the input's length (`skip_fuel`, `decodeLoop_fuel`);
- `readVarint` byte by byte (`readVarint_prefix`: the accumulated value after `i` bytes with their
  continuation bit), as `ConsumeVarint`'s loop reads it;
- `skip` with an explicit stack of open groups (`skipStack`), as `SkipField`'s loop keeps it;
- the inverses (`readVarint_inv`, `skip_inv`) and **`decode_ufWire`**: the unknown fields the decoder
  leaves are `ufWire` (the decoded object's invariant, `UfWire.lean`).
-/
module

public import Proof.google_golang_org.protobuf.proto.Wire

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace Wire

/-! ## Suffixes -/

theorem readVarintK_suffix : ∀ (k : Nat) (bs : List w8) (v : Nat) (r : List w8),
    readVarintK k bs = some (v, r) → ∃ pre, bs = pre ++ r ∧ pre ≠ []
  | _, [], _, _, h => by simp [readVarintK] at h
  | k, b :: bs, v, r, h => by
    simp only [readVarintK] at h
    by_cases h9 : k = 9
    · simp only [h9, ite_true] at h
      by_cases hb : b.toNat < 2
      · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact ⟨[b], rfl, by simp⟩
      · simp [hb] at h
    · simp only [h9, ite_false] at h
      by_cases hb : b.toNat < 128
      · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact ⟨[b], rfl, by simp⟩
      · simp only [hb, ite_false] at h
        cases hr : readVarintK (k + 1) bs with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨v', r'⟩ := p
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          obtain ⟨pre, hpre, -⟩ := readVarintK_suffix (k + 1) bs v' r' hr
          exact ⟨b :: pre, by simp [hpre], by simp⟩

theorem readVarint_suffix {bs r : List w8} {v : Nat} (h : readVarint bs = some (v, r)) :
    r.length < bs.length := by
  obtain ⟨pre, rfl, hne⟩ := readVarintK_suffix 0 bs v r h
  simp only [List.length_append]
  have : pre.length ≠ 0 := by simpa using hne
  omega

/-- What `readVarint` leaves is the input after the varint's bytes. -/
theorem readVarint_drop {bs r : List w8} {v : Nat} (h : readVarint bs = some (v, r)) :
    r = bs.drop (bs.length - r.length) := by
  obtain ⟨pre, rfl, -⟩ := readVarintK_suffix 0 bs v r h
  simp

theorem drop_of_append {bs v r : List w8} (h : bs = v ++ r) : r = bs.drop (bs.length - r.length) := by
  subst h; simp

/-- What `readTag` leaves is the input after the tag's bytes. -/
theorem readTag_drop {lim : Nat} {bs r : List w8} {n w : Nat} (h : readTag lim bs = some (n, w, r)) :
    r = bs.drop (bs.length - r.length) := by
  unfold readTag at h
  cases hv : readVarint bs with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨t, r'⟩ := p
    simp only [hv] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact readVarint_drop hv

theorem readTag_suffix {lim : Nat} {bs r : List w8} {n w : Nat}
    (h : readTag lim bs = some (n, w, r)) : r.length < bs.length := by
  unfold readTag at h
  cases hv : readVarint bs with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨t, r'⟩ := p
    simp only [hv] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact readVarint_suffix hv

/-- What a tag says (`readTag`): a number in `1 .. lim - 1`, a wire type below 8. -/
theorem readTag_bounds {lim : Nat} {bs r : List w8} {n w : Nat}
    (h : readTag lim bs = some (n, w, r)) : 1 ≤ n ∧ n < lim ∧ w < 8 := by
  unfold readTag at h
  cases hv : readVarint bs with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨t, r'⟩ := p
    simp only [hv] at h
    split at h
    · simp at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      refine ⟨by omega, by omega, Nat.mod_lt _ (by decide)⟩

theorem readFixed_some {k : Nat} {bs r : List w8} {x : Nat} (h : readFixed k bs = some (x, r)) :
    k ≤ bs.length ∧ x = leNat (bs.take k) ∧ r = bs.drop k := by
  unfold readFixed at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, rfl, rfl⟩

theorem readFixed_none {k : Nat} {bs : List w8} : readFixed k bs = none ↔ bs.length < k := by
  unfold readFixed; split <;> simp_all

theorem readLen_some {bs body r : List w8} (h : readLen bs = some (body, r)) :
    ∃ m r0, readVarint bs = some (m, r0) ∧ m ≤ r0.length ∧ body = r0.take m ∧ r = r0.drop m := by
  unfold readLen at h
  cases hv : readVarint bs with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨m, r0⟩ := p
    simp only [hv] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m, r0, rfl, by omega, rfl, rfl⟩

theorem readLen_suffix {bs body r : List w8} (h : readLen bs = some (body, r)) :
    r.length < bs.length := by
  obtain ⟨m, r0, hv, -, -, rfl⟩ := readLen_some h
  have := readVarint_suffix hv
  simp only [List.length_drop]; omega

/-! ## Skipping a scalar -/

/-- `skip` of a value that is not a group (`pbcodec`'s `skipScalar`): the input after a varint (0),
8 bytes (1), a length-delimited value (2), 4 bytes (5); any other wire type is an error. -/
def skipScalar (wt : Nat) (bs : List w8) : Option (List w8) :=
  if wt = 0 then (readVarint bs).map (·.2)
  else if wt = 1 then (readFixed 8 bs).map (·.2)
  else if wt = 2 then (readLen bs).map (·.2)
  else if wt = 5 then (readFixed 4 bs).map (·.2)
  else none

theorem skip_scalar (fuel g num wt : Nat) (bs : List w8) (h : wt ≠ 3) :
    skip (fuel + 1) g num wt bs = skipScalar wt bs := by
  unfold skipScalar
  by_cases h0 : wt = 0
  · subst h0; simp [skip]
  by_cases h1 : wt = 1
  · subst h1; simp [skip]
  by_cases h2 : wt = 2
  · subst h2; simp [skip]
  by_cases h5 : wt = 5
  · subst h5; simp [skip]
  simp only [h0, h1, h2, h5, ite_false]
  by_cases h4 : wt = 4
  · subst h4; simp [skip]
  · obtain ⟨k, rfl⟩ : ∃ k, wt = k + 6 := ⟨wt - 6, by omega⟩
    simp [skip]

theorem skip_group (fuel g num : Nat) (bs : List w8) :
    skip (fuel + 1) g num 3 bs =
      if g = 0 then none
      else
        match readTag (2 ^ 31) bs with
        | none => none
        | some (num2, wt2, r) =>
          if wt2 = 4 then (if num2 = num then some r else none)
          else
            match skip fuel (g - 1) num2 wt2 r with
            | none => none
            | some r' => skip fuel g num 3 r' := by
  simp only [skip]
  by_cases hg : g = 0
  · simp [hg]
  · simp only [hg, ite_false]
    cases ht : readTag (2 ^ 31) bs with
    | none => simp
    | some t =>
      obtain ⟨n2, w2, r⟩ := t
      simp only
      by_cases h4 : w2 = 4
      · simp [h4]
      · simp only [h4, ite_false]
        cases hk : skip fuel (g - 1) n2 w2 r <;> simp

theorem skipScalar_suffix {wt : Nat} {bs r : List w8} (h : skipScalar wt bs = some r) :
    r.length < bs.length := by
  unfold skipScalar at h
  split at h
  · cases hv : readVarint bs with
    | none => simp [hv] at h
    | some p => simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
                exact readVarint_suffix (r := p.2) (v := p.1) (by rw [hv])
  split at h
  · cases hv : readFixed 8 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      rw [hr, List.length_drop]; omega
  split at h
  · cases hv : readLen bs with
    | none => simp [hv] at h
    | some p => simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
                exact readLen_suffix (body := p.1) (by rw [hv])
  split at h
  · cases hv : readFixed 4 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      rw [hr, List.length_drop]; omega
  · simp at h

/-- What `skip` leaves is a suffix of its input. -/
theorem skip_suffix : ∀ (fuel g num wt : Nat) (bs r : List w8), skip fuel g num wt bs = some r →
    r.length ≤ bs.length
  | 0, _, _, _, _, _, h => by simp [skip] at h
  | fuel + 1, g, num, wt, bs, r, h => by
    by_cases h3 : wt = 3
    · subst h3
      rw [skip_group] at h
      split at h
      · simp at h
      cases ht : readTag (2 ^ 31) bs with
      | none => simp [ht] at h
      | some t =>
        obtain ⟨num2, wt2, r1⟩ := t
        have hs1 := readTag_suffix ht
        simp only [ht] at h
        split at h
        · split at h
          · simp only [Option.some.injEq] at h; subst h; omega
          · simp at h
        · cases hk : skip fuel (g - 1) num2 wt2 r1 with
          | none => simp [hk] at h
          | some r' =>
            simp only [hk] at h
            have := skip_suffix fuel (g - 1) num2 wt2 r1 r' hk
            have := skip_suffix fuel g num 3 r' r h
            omega
    · rw [skip_scalar _ _ _ _ _ h3] at h
      exact Nat.le_of_lt (skipScalar_suffix h)

/-- **The fuel of `skip` does not matter** once it is above the input's length. -/
theorem skip_fuel : ∀ (f1 f2 g num wt : Nat) (bs : List w8), bs.length < f1 → bs.length < f2 →
    skip f1 g num wt bs = skip f2 g num wt bs
  | 0, _, _, _, _, _, h1, _ => absurd h1 (by omega)
  | _ + 1, 0, _, _, _, _, _, h2 => absurd h2 (by omega)
  | f1 + 1, f2 + 1, g, num, wt, bs, h1, h2 => by
    by_cases h3 : wt = 3
    · subst h3
      rw [skip_group, skip_group]
      split
      · rfl
      cases ht : readTag (2 ^ 31) bs with
      | none => rfl
      | some t =>
        obtain ⟨num2, wt2, r1⟩ := t
        have hs1 := readTag_suffix ht
        simp only
        split
        · rfl
        rw [skip_fuel f1 f2 (g - 1) num2 wt2 r1 (by omega) (by omega)]
        cases hk : skip f2 (g - 1) num2 wt2 r1 with
        | none => rfl
        | some r' =>
          have := skip_suffix f2 (g - 1) num2 wt2 r1 r' hk
          simp only
          exact skip_fuel f1 f2 g num 3 r' (by omega) (by omega)
    · rw [skip_scalar _ _ _ _ _ h3, skip_scalar _ _ _ _ _ h3]

/-- `skip` with its fuel the input's length plus one (as the decoder and `SkipField` call it). -/
abbrev skipE (g num wt : Nat) (bs : List w8) : Option (List w8) := skip (bs.length + 1) g num wt bs

theorem skipE_eq (fuel g num wt : Nat) (bs : List w8) (h : bs.length < fuel) :
    skip fuel g num wt bs = skipE g num wt bs :=
  skip_fuel _ _ _ _ _ _ h (by omega)

theorem readKnown_suffix {wt : Nat} {bs r : List w8} {v : FVal} (h : readKnown wt bs = some (v, r)) :
    r.length < bs.length := by
  unfold readKnown at h
  split at h
  · cases hv : readVarint bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact readVarint_suffix (v := p.1) (by rw [hv])
  · cases hv : readFixed 8 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      rw [hr, List.length_drop]; omega
  · cases hv : readLen bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact readLen_suffix (body := p.1) (by rw [hv])
  · cases hv : readFixed 4 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      rw [hr, List.length_drop]; omega
  · simp at h

/-- **The fuel of `decodeLoop` does not matter** once it is above the input's length. -/
theorem decodeLoop_fuel (s : FieldSchema) : ∀ (f1 f2 : Nat) (bs : List w8), bs.length < f1 →
    bs.length < f2 → decodeLoop s f1 bs = decodeLoop s f2 bs
  | 0, _, _, h1, _ => absurd h1 (by omega)
  | _ + 1, 0, _, _, h2 => absurd h2 (by omega)
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    simp only [decodeLoop]
    split
    · rfl
    cases ht : readTag (2 ^ 29) bs with
    | none => rfl
    | some t =>
      obtain ⟨num, wt, r⟩ := t
      have hs := readTag_suffix ht
      simp only
      split
      · rfl
      split
      · cases hk : readKnown wt r with
        | none => rfl
        | some q =>
          obtain ⟨v, r'⟩ := q
          have := readKnown_suffix hk
          simp only
          rw [decodeLoop_fuel s f1 f2 r' (by omega) (by omega)]
      · cases hk : skip (r.length + 1) 10001 num wt r with
        | none => rfl
        | some r' =>
          have := skip_suffix _ _ _ _ _ _ hk
          simp only
          rw [decodeLoop_fuel s f1 f2 r' (by omega) (by omega)]

/-- `decodeLoop` with its fuel the input's length plus one (`decode`). -/
theorem decodeLoop_eq_decode (s : FieldSchema) (fuel : Nat) (bs : List w8) (h : bs.length < fuel) :
    decodeLoop s fuel bs = decode s bs :=
  decodeLoop_fuel s _ _ _ h (by omega)

/-- **One step of the decoder** (`unmarshalPointer`'s loop body), on a non-empty input. -/
theorem decode_step (s : FieldSchema) (bs : List w8) (hne : bs ≠ []) :
    decode s bs =
      match readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else if known s num wt then
          match readKnown wt r with
          | none => none
          | some (v, r') => (decode s r').map fun p => ((num, v) :: p.1, p.2)
        else
          match skipE 10001 num wt r with
          | none => none
          | some r' => (decode s r').map fun p => (p.1, tag num wt ++ r.take (r.length - r'.length) ++ p.2) := by
  conv => lhs; unfold decode; rw [decodeLoop]
  simp only [hne, ite_false]
  cases ht : readTag (2 ^ 29) bs with
  | none => simp
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    have hs := readTag_suffix ht
    simp only
    by_cases h4 : wt = 4
    · simp [h4]
    simp only [h4, ite_false]
    by_cases hkn : known s num wt = true
    · simp only [hkn, ite_true]
      cases hk : readKnown wt r with
      | none => simp
      | some q =>
        obtain ⟨v, r'⟩ := q
        have := readKnown_suffix hk
        simp only
        rw [decodeLoop_eq_decode s bs.length r' (by omega)]
    · simp only [hkn, Bool.false_eq_true, ite_false]
      cases hk : skip (r.length + 1) 10001 num wt r with
      | none => simp [skipE, hk]
      | some r' =>
        have := skip_suffix _ _ _ _ _ _ hk
        simp only [skipE, hk]
        rw [decodeLoop_eq_decode s bs.length r' (by omega)]

/-! ## `readVarint` byte by byte -/

/-- The value of the first `i` bytes' low seven bits, little-endian (`ConsumeVarint`'s `v` after `i`
iterations). -/
def varintAcc (bs : List w8) : Nat → Nat
  | 0 => 0
  | i + 1 => varintAcc bs i + (bs.getD i 0).toNat % 128 * 2 ^ (7 * i)

theorem varintAcc_lt (bs : List w8) : ∀ i, varintAcc bs i < 2 ^ (7 * i)
  | 0 => by simp [varintAcc]
  | i + 1 => by
    have ih := varintAcc_lt bs i
    have hb : (bs.getD i 0).toNat % 128 < 128 := Nat.mod_lt _ (by decide)
    simp only [varintAcc]
    rw [show 7 * (i + 1) = 7 * i + 7 by omega, Nat.pow_add]
    have : (bs.getD i 0).toNat % 128 * 2 ^ (7 * i) ≤ 127 * 2 ^ (7 * i) :=
      Nat.mul_le_mul_right _ (by omega)
    have h7 : (2 : Nat) ^ 7 = 128 := rfl
    rw [h7]; omega

/-- **`readVarint` after `i` bytes with their continuation bit**: the value is the accumulated one
plus `2^(7i)` times the value of the rest, read from byte `i` on. -/
theorem readVarint_prefix : ∀ (i : Nat) (bs : List w8), i ≤ 9 →
    (∀ j < i, ∃ h : j < bs.length, 128 ≤ (bs[j]'h).toNat) →
    readVarint bs = (readVarintK i (bs.drop i)).map fun p => (varintAcc bs i + 2 ^ (7 * i) * p.1, p.2)
  | 0, bs, _, _ => by
    simp only [readVarint, List.drop_zero, varintAcc, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
      Nat.zero_add]
    cases readVarintK 0 bs <;> simp
  | i + 1, bs, hi, hc => by
    rw [readVarint_prefix i bs (by omega) (fun j hj => hc j (by omega))]
    obtain ⟨hil, hb⟩ := hc i (by omega)
    have hd : bs.drop i = bs[i] :: bs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hil]
    rw [hd, readVarintK]
    have h9 : i ≠ 9 := by omega
    simp only [h9, ite_false, show ¬ bs[i].toNat < 128 by omega]
    cases hr : readVarintK (i + 1) (bs.drop (i + 1)) with
    | none => rfl
    | some p =>
      obtain ⟨v, r⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      have hg : bs.getD i 0 = bs[i] := by simp [List.getD_eq_getElem?_getD, hil]
      simp only [varintAcc, hg]
      rw [show 7 * (i + 1) = 7 * i + 7 by omega, Nat.pow_add]
      have h7 : (2 : Nat) ^ 7 = 128 := rfl
      rw [h7]
      have : bs[i].toNat - 128 = bs[i].toNat % 128 := by
        have := bs[i].isLt; omega
      rw [this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (7 * i)) (bs[i].toNat % 128)]
      omega

theorem varintAcc_succ (bs : List w8) (i : Nat) (hil : i < bs.length) :
    varintAcc bs (i + 1) = varintAcc bs i + (bs[i]'hil).toNat % 128 * 2 ^ (7 * i) := by
  simp [varintAcc, List.getD_eq_getElem?_getD, hil]

/-- `readVarint` ends at byte `i` (no continuation bit; at the 10th byte, 0 or 1). -/
theorem readVarint_stop (bs : List w8) (i : Nat) (hi : i ≤ 9)
    (hc : ∀ j < i, ∃ h : j < bs.length, 128 ≤ (bs[j]'h).toNat) (hil : i < bs.length)
    (hlt : (bs[i]'hil).toNat < 128) (h9 : i = 9 → (bs[i]'hil).toNat < 2) :
    readVarint bs = some (varintAcc bs i + 2 ^ (7 * i) * (bs[i]'hil).toNat, bs.drop (i + 1)) := by
  rw [readVarint_prefix i bs hi hc, List.drop_eq_getElem_cons hil, readVarintK]
  by_cases e : i = 9
  · have := h9 e
    simp only [e, ite_true] at this ⊢
    simp [this]
  · simp [e, hlt]

/-- `readVarint` fails at a 10th byte above 1. -/
theorem readVarint_bad10 (bs : List w8) (hc : ∀ j < 9, ∃ h : j < bs.length, 128 ≤ (bs[j]'h).toNat)
    (hil : 9 < bs.length) (hb : ¬ (bs[9]'hil).toNat < 2) : readVarint bs = none := by
  rw [readVarint_prefix 9 bs (by omega) hc, List.drop_eq_getElem_cons hil, readVarintK]
  simp [hb]

/-- `readVarint` fails when the input ends before the varint does. -/
theorem readVarint_short (bs : List w8) (i : Nat) (hi : i ≤ 9)
    (hc : ∀ j < i, ∃ h : j < bs.length, 128 ≤ (bs[j]'h).toNat) (hl : bs.length ≤ i) :
    readVarint bs = none := by
  rw [readVarint_prefix i bs hi hc, List.drop_eq_nil_of_le hl]
  rfl

/-! ## Inverses -/

theorem vshape_ne_nil {bs : List w8} (h : VShape bs) : bs ≠ [] := by
  intro e; subst e; exact h

theorem shape_isVarint : ∀ (bs : List w8), VShape bs → bs.length ≤ 10 → varintVal bs < 2 ^ 64 →
    IsVarint bs
  | [], h, _, _ => h.elim
  | [b], h, _, hv => by
    refine ⟨by simp, by simp, ?_, ?_, hv⟩
    · intro i hi; simp at hi
    · intro x hx; simp at hx; subst hx; exact h
  | b :: b' :: t, h, hl, hv => by
    obtain ⟨h1, h2⟩ := h
    have ih := shape_isVarint (b' :: t) h2 (by simp at hl ⊢; omega)
      (by simp only [varintVal] at hv ⊢; omega)
    obtain ⟨-, -, hc, hlast, -⟩ := ih
    refine ⟨by simp, hl, ?_, ?_, hv⟩
    · intro i hi
      cases i with
      | zero => simpa using h1
      | succ i => simpa using hc i (by simp at hi ⊢; omega)
    · intro x hx
      exact hlast x (by rw [List.getLast?_cons_cons] at hx; exact hx)

theorem readVarintK_inv : ∀ (k : Nat) (bs : List w8) (x : Nat) (r : List w8), k ≤ 9 →
    readVarintK k bs = some (x, r) →
    ∃ pre, bs = pre ++ r ∧ VShape pre ∧ pre.length + k ≤ 10 ∧ varintVal pre = x ∧
      x < 2 ^ (64 - 7 * k)
  | _, [], _, _, _, h => by simp [readVarintK] at h
  | k, b :: bs, x, r, hk, h => by
    have hb256 := b.isLt
    simp only [readVarintK] at h
    by_cases h9 : k = 9
    · subst h9
      simp only [ite_true] at h
      by_cases hb : b.toNat < 2
      · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[b], rfl, by simp only [VShape]; omega, by simp, ?_, by simpa using hb⟩
        simp only [varintVal]; omega
      · simp [hb] at h
    · simp only [h9, ite_false] at h
      by_cases hb : b.toNat < 128
      · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[b], rfl, hb, by simp; omega, by simp only [varintVal]; omega, ?_⟩
        have : 2 ^ 8 ≤ 2 ^ (64 - 7 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        have h8 : (2 : Nat) ^ 8 = 256 := rfl
        omega
      · simp only [hb, ite_false] at h
        cases hr : readVarintK (k + 1) bs with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨v, r'⟩ := p
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨pre, hpre, hsh, hl, hv, hlt⟩ := readVarintK_inv (k + 1) bs v r' (by omega) hr
          refine ⟨b :: pre, by simp [hpre], ?_, by simp; omega, ?_, ?_⟩
          · obtain ⟨b', t, rfl⟩ : ∃ b' t, pre = b' :: t := by
              cases pre with
              | nil => exact absurd rfl (vshape_ne_nil hsh)
              | cons b' t => exact ⟨b', t, rfl⟩
            exact ⟨by omega, hsh⟩
          · simp only [varintVal]; omega
          · rw [pow_seven_step k (by omega)]; omega

theorem readVarint_inv {bs r : List w8} {x : Nat} (h : readVarint bs = some (x, r)) :
    ∃ pre, bs = pre ++ r ∧ IsVarint pre ∧ varintVal pre = x := by
  obtain ⟨pre, hpre, hsh, hl, hv, hlt⟩ := readVarintK_inv 0 bs x r (by omega) h
  exact ⟨pre, hpre, shape_isVarint pre hsh (by omega) (by rw [hv]; simpa using hlt), hv⟩

theorem readTag_inv {lim : Nat} {bs r : List w8} {n w : Nat} (h : readTag lim bs = some (n, w, r)) :
    ∃ tg, bs = tg ++ r ∧ IsVarint tg ∧ varintVal tg = n * 8 + w := by
  unfold readTag at h
  cases hv : readVarint bs with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨t, r'⟩ := p
    simp only [hv] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨tg, h1, h2, h3⟩ := readVarint_inv hv
      exact ⟨tg, h1, h2, by rw [h3]; omega⟩

theorem skipScalar_inv {wt g num : Nat} {bs r : List w8} (h : skipScalar wt bs = some r) :
    ∃ v, bs = v ++ r ∧ WVal g num wt v := by
  unfold skipScalar at h
  split at h
  · rename_i h0; subst h0
    cases hv : readVarint bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨pre, h1, h2, -⟩ := readVarint_inv (x := p.1) (r := p.2) (by rw [hv])
      exact ⟨pre, h1, .varint _ _ _ h2⟩
  split at h
  · rename_i _ h1; subst h1
    cases hv : readFixed 8 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      exact ⟨bs.take 8, by rw [hr, List.take_append_drop], .i64 _ _ _ (by simp; omega)⟩
  split at h
  · rename_i _ _ h2; subst h2
    cases hv : readLen bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨m, r0, hv0, hm, hb, hr⟩ := readLen_some (body := p.1) (r := p.2) (by rw [hv])
      obtain ⟨pre, h1, h2, h3⟩ := readVarint_inv hv0
      refine ⟨pre ++ r0.take m, ?_, .len _ _ _ _ h2 (by rw [h3]; simp; omega)⟩
      rw [h1, hr, List.append_assoc, List.take_append_drop]
  split at h
  · rename_i _ _ _ h5; subst h5
    cases hv : readFixed 4 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      exact ⟨bs.take 4, by rw [hr, List.take_append_drop], .i32 _ _ _ (by simp; omega)⟩
  · simp at h

theorem skipScalar_drop {wt : Nat} {bs r : List w8} (h : skipScalar wt bs = some r) :
    r = bs.drop (bs.length - r.length) := by
  obtain ⟨v, hv, -⟩ := skipScalar_inv (g := 0) (num := 0) h
  exact drop_of_append hv

/-- **What `skip` reads is a well-formed value** (`WVal`; the converse of `skip_wval`). -/
theorem skip_inv : ∀ (fuel g num wt : Nat) (bs r : List w8), skip fuel g num wt bs = some r →
    ∃ v, bs = v ++ r ∧ WVal g num wt v
  | 0, _, _, _, _, _, h => by simp [skip] at h
  | fuel + 1, g, num, wt, bs, r, h => by
    by_cases h3 : wt = 3
    · subst h3
      rw [skip_group] at h
      split at h
      · simp at h
      rename_i hg
      obtain ⟨d, rfl⟩ : ∃ d, g = d + 1 := ⟨g - 1, by omega⟩
      cases ht : readTag (2 ^ 31) bs with
      | none => simp [ht] at h
      | some t =>
        obtain ⟨num2, wt2, r1⟩ := t
        obtain ⟨tg, hbs, htv, htval⟩ := readTag_inv ht
        obtain ⟨hn1, hn2, hw⟩ := readTag_bounds ht
        simp only [ht] at h
        split at h
        · rename_i h4; subst h4
          split at h
          · rename_i hn; subst hn
            simp only [Option.some.injEq] at h; subst h
            refine ⟨[] ++ tg, by simpa using hbs, .group _ _ _ _ (.nil _) ⟨hn1, ?_, ?_⟩⟩
            · simpa using hn2
            · simp only [Bool.false_eq_true, ite_false]; exact ⟨htv, htval⟩
          · simp at h
        · rename_i h4
          cases hk : skip fuel d num2 wt2 r1 with
          | none => simp [hk] at h
          | some r' =>
            simp only [Nat.add_sub_cancel, hk] at h
            obtain ⟨v1, hr1, hv1⟩ := skip_inv fuel d num2 wt2 r1 r' hk
            obtain ⟨v2, hr', hv2⟩ := skip_inv fuel (d + 1) num 3 r' r h
            cases hv2 with
            | group _ _ body etag hb he =>
              refine ⟨tg ++ v1 ++ body ++ etag, ?_, ?_⟩
              · rw [hbs, hr1, hr']; simp
              · have hf : WFields d (tg ++ v1 ++ body) :=
                  .cons _ _ _ _ _ _ ⟨hn1, by simpa using hn2,
                    by simp only [Bool.false_eq_true, ite_false]; exact ⟨htv, htval⟩⟩ hv1 hb
                have := WVal.group d num _ etag hf he
                simpa [List.append_assoc] using this
    · rw [skip_scalar _ _ _ _ _ h3] at h
      exact skipScalar_inv h

theorem skip_drop {fuel g num wt : Nat} {bs r : List w8} (h : skip fuel g num wt bs = some r) :
    r = bs.drop (bs.length - r.length) := by
  obtain ⟨v, hv, -⟩ := skip_inv fuel g num wt bs r h
  exact drop_of_append hv

theorem readKnown_drop {wt : Nat} {bs r : List w8} {v : FVal} (h : readKnown wt bs = some (v, r)) :
    r = bs.drop (bs.length - r.length) := by
  unfold readKnown at h
  split at h
  · cases hv : readVarint bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact readVarint_drop (v := p.1) (by rw [hv])
  · cases hv : readFixed 8 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      rw [hr, List.length_drop]; congr 1; omega
  · cases hv : readLen bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨m, r0, hv0, hm, -, hr⟩ := readLen_some (body := p.1) (r := p.2) (by rw [hv])
      have hd := readVarint_drop hv0
      have hs := readVarint_suffix hv0
      rw [hr, hd, List.drop_drop, List.length_drop]
      congr 1; omega
  · cases hv : readFixed 4 bs with
    | none => simp [hv] at h
    | some p =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨hk, -, hr⟩ := readFixed_some (x := p.1) (r := p.2) (by rw [hv])
      rw [hr, List.length_drop]; congr 1; omega
  · simp at h

theorem known_false_routed {s : FieldSchema} {num wt : Nat} (h : known s num wt = false) :
    Routed s num wt := by
  intro p hp h1 h2
  have : known s num wt = true := by
    simp only [known, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
    exact ⟨p, hp, h1, h2⟩
  rw [this] at h; exact Bool.noConfusion h

/-- **The unknown fields the decoder leaves are `ufWire`** at the schema. -/
theorem decodeLoop_ufWire (s : FieldSchema) : ∀ (fuel : Nat) (bs : List w8)
    (ks : List (Nat × FVal)) (uf : List w8), decodeLoop s fuel bs = some (ks, uf) → ufWire s uf
  | 0, _, _, _, h => by simp [decodeLoop] at h
  | fuel + 1, bs, ks, uf, h => by
    simp only [decodeLoop] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact .nil
    cases ht : readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some t =>
      obtain ⟨num, wt, r⟩ := t
      obtain ⟨hn1, hn2, hw⟩ := readTag_bounds ht
      simp only [ht] at h
      split at h
      · simp at h
      split at h
      · cases hk : readKnown wt r with
        | none => simp [hk] at h
        | some q =>
          obtain ⟨v, r'⟩ := q
          simp only [hk] at h
          cases hd : decodeLoop s fuel r' with
          | none => simp [hd] at h
          | some p =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact decodeLoop_ufWire s fuel r' p.1 p.2 hd
      · rename_i hkn
        cases hk : skip (r.length + 1) 10001 num wt r with
        | none => simp [hk] at h
        | some r' =>
          simp only [hk] at h
          cases hd : decodeLoop s fuel r' with
          | none => simp [hd] at h
          | some p =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            obtain ⟨v, hr, hv⟩ := skip_inv _ _ _ _ _ _ hk
            have htake : r.take (r.length - r'.length) = v := by
              subst hr; simp
            rw [htake]
            exact .cons num wt (tag num wt) v p.2 ⟨hn1, by simpa using hn2, by simp [tag]⟩ hv
              (known_false_routed (by simpa using hkn))
              (decodeLoop_ufWire s fuel r' p.1 p.2 hd)

theorem decode_ufWire {s : FieldSchema} {bs : List w8} {ks : List (Nat × FVal)} {uf : List w8}
    (h : decode s bs = some (ks, uf)) : ufWire s uf :=
  decodeLoop_ufWire s _ bs ks uf h

/-! ## `skip` of a group with an explicit stack (`SkipField`'s loop) -/

/-- The groups still open, innermost first (`SkipField`'s `open`, reversed), each read to its end
tag by `skip` at the nesting its depth allows (`10001` for the outermost), from `r` on: the input
after the outermost one's end tag. -/
def skipStack : List Nat → List w8 → Option (List w8)
  | [], r => some r
  | n :: rest, r =>
    match skipE (10001 - rest.length) n 3 r with
    | none => none
    | some r' => skipStack rest r'

theorem skipStack_single (num : Nat) (bs : List w8) :
    skipStack [num] bs = skipE 10001 num 3 bs := by
  simp only [skipStack, List.length_nil, Nat.sub_zero]
  cases skipE 10001 num 3 bs <;> rfl

theorem skipStack_tagNone {n : Nat} {rest : List Nat} {r : List w8} (ht : readTag (2 ^ 31) r = none) :
    skipStack (n :: rest) r = none := by
  conv => lhs; rw [skipStack, skipE, skip_group]
  simp [ht]

theorem skipStack_end {n : Nat} {rest : List Nat} {r r1 : List w8} {n2 : Nat}
    (hl : rest.length ≤ 10000) (ht : readTag (2 ^ 31) r = some (n2, 4, r1)) :
    skipStack (n :: rest) r = if n2 = n then skipStack rest r1 else none := by
  conv => lhs; rw [skipStack, skipE, skip_group]
  simp only [ht, show ¬ 10001 - rest.length = 0 by omega, ite_false, ite_true]
  by_cases h : n2 = n <;> simp [h]

theorem skipStack_open {n : Nat} {rest : List Nat} {r r1 : List w8} {n2 : Nat}
    (hl : rest.length ≤ 10000) (ht : readTag (2 ^ 31) r = some (n2, 3, r1)) :
    skipStack (n :: rest) r =
      if rest.length = 10000 then none else skipStack (n2 :: n :: rest) r1 := by
  have hs := readTag_suffix ht
  conv => lhs; rw [skipStack, skipE, skip_group]
  simp only [ht, show ¬ 10001 - rest.length = 0 by omega, ite_false,
    show ¬ (3 : Nat) = 4 by decide]
  rw [skipE_eq r.length _ _ _ r1 hs]
  by_cases h10 : rest.length = 10000
  · simp only [h10, ite_true]
    simp [skipE, skip_group]
  · simp only [h10, ite_false]
    conv => rhs; rw [skipStack]
    simp only [List.length_cons]
    rw [show 10001 - rest.length - 1 = 10001 - (rest.length + 1) by omega]
    cases hk : skipE (10001 - (rest.length + 1)) n2 3 r1 with
    | none => simp
    | some r' =>
      have := skip_suffix _ _ _ _ _ _ hk
      simp only
      rw [skipE_eq r.length _ _ _ r' (by omega), skipStack]

theorem skipStack_scalar {n : Nat} {rest : List Nat} {r r1 : List w8} {n2 wt2 : Nat}
    (hl : rest.length ≤ 10000) (ht : readTag (2 ^ 31) r = some (n2, wt2, r1)) (h3 : wt2 ≠ 3)
    (h4 : wt2 ≠ 4) :
    skipStack (n :: rest) r =
      match skipScalar wt2 r1 with
      | none => none
      | some r2 => skipStack (n :: rest) r2 := by
  have hs := readTag_suffix ht
  obtain ⟨f, hf⟩ : ∃ f, r.length = f + 1 := ⟨r.length - 1, by omega⟩
  conv => lhs; rw [skipStack, skipE, skip_group]
  simp only [ht, show ¬ 10001 - rest.length = 0 by omega, ite_false, h4]
  rw [hf, skip_scalar _ _ _ _ _ h3]
  cases hk : skipScalar wt2 r1 with
  | none => simp
  | some r2 =>
    have := skipScalar_suffix hk
    simp only
    rw [← hf, skipE_eq r.length _ _ _ r2 (by omega)]
    conv => rhs; rw [skipStack]

end Wire
end EtcdGrove
end Perennial

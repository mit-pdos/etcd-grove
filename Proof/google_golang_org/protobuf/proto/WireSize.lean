/-
**A minimal varint is no longer than what a decoder read** (#37, 2026-12-03): the generic varint-size
facts the decoded-size bounds of `PbCodecOk`'s `PbModelUnmarshal` conjunct rest on (`size c ≤ 2 *
bs.length`): `walpb.Record`'s (`PbRecordDecSize.lean`, where they were first proved) and
`raftpb.Entry`'s (`Proof/go_etcd_io/raft/v3/PbEntryDecSize.lean`); and (moved from walpb's
`PbSnapshotDecSize.lean` on 2026-12-03, names unchanged, for raft's `Message`, `PbMsgDecSize.lean`) a sum's and
a truncated value's minimal varint (`varintSize_add_le`, `varintSize_ofNat_le`) and `decode_size`: what
`Wire.decode` reads re-encodes (`Wire.encFields`, the unknown fields as read) to at most its input. Pure.
-/
module

public import Proof.google_golang_org.protobuf.proto.WireRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

theorem varintSize_pos1 (n : Nat) : 1 ≤ varintSize n := by
  unfold varintSize
  have := Wire.varintEnc_ne_nil n
  cases h : varintEnc n with
  | nil => exact absurd h this
  | cons _ _ => simp

/-- The minimal varint of a value is no longer than any (non-empty) varint of it. -/
theorem varintSize_val_le : ∀ (l : List w8), varintSize (varintVal l) ≤ max 1 l.length
  | [] => by
    simp only [varintVal, List.length_nil]
    rw [varintSize, Wire.varintEnc_lt128 (by decide)]; simp
  | b :: t => by
    have ih := varintSize_val_le t
    have hb := b.isLt
    simp only [varintVal, List.length_cons]
    by_cases h : b.toNat % 128 + 128 * varintVal t < 128
    · simp only [varintSize, Wire.varintEnc_lt128 h]; simp
    · simp only [varintSize] at ih ⊢
      rw [Wire.varintEnc_ge128 h, List.length_cons]
      have hq : (b.toNat % 128 + 128 * varintVal t) / 128 = varintVal t := by omega
      rw [hq]
      cases t with
      | nil => simp [varintVal] at h; omega
      | cons x t => simp only [List.length_cons] at ih ⊢; omega

/-- `varintSize` is monotone. -/
theorem varintSize_mono : ∀ (b a : Nat), a ≤ b → varintSize a ≤ varintSize b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hab
    by_cases ha : a < 128
    · have := varintSize_pos1 b
      simp only [varintSize, Wire.varintEnc_lt128 ha] at this ⊢
      simpa using this
    · have hb : ¬ b < 128 := by omega
      simp only [varintSize] at ih ⊢
      rw [Wire.varintEnc_ge128 ha, Wire.varintEnc_ge128 hb, List.length_cons, List.length_cons]
      have := ih (b / 128) (by omega) (a / 128) (Nat.div_le_div_right hab)
      omega

/-- A varint read from `bs`: its minimal re-encoding is no longer than what was read. -/
theorem readVarint_size {bs r : List w8} {x : Nat} (h : Wire.readVarint bs = some (x, r)) :
    varintSize x + r.length ≤ bs.length ∧ x < 2 ^ 64 := by
  obtain ⟨pre, rfl, hv, rfl⟩ := Wire.readVarint_inv h
  have := varintSize_val_le pre
  obtain ⟨h1, -, -, -, h5⟩ := hv
  refine ⟨?_, h5⟩
  simp only [List.length_append]
  omega

/-! ## Varint sizes -/

theorem varintSize_lt_pow (n : Nat) : n < 128 ^ varintSize n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 128
    · simp only [varintSize, Wire.varintEnc_lt128 h, List.length_singleton, Nat.pow_one]; exact h
    · have := ih (n / 128) (by omega)
      simp only [varintSize] at this ⊢
      rw [Wire.varintEnc_ge128 h, List.length_cons, Nat.pow_succ]
      omega

theorem varintSize_le_of_lt128 : ∀ (k n : Nat), n < 128 ^ (k + 1) → varintSize n ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [Nat.zero_add, Nat.pow_one] at h
    simp [varintSize, Wire.varintEnc_lt128 h]
  | succ k ih =>
    intro n h
    by_cases hn : n < 128
    · simp [varintSize, Wire.varintEnc_lt128 hn]
    · have := ih (n / 128) (by rw [Nat.pow_succ] at h; omega)
      simp only [varintSize] at this ⊢
      rw [Wire.varintEnc_ge128 hn, List.length_cons]
      omega

/-- The minimal varint of a sum is at most both's. -/
theorem varintSize_add_le (a b : Nat) : varintSize (a + b) ≤ varintSize a + varintSize b := by
  have ha := varintSize_lt_pow a
  have hb := varintSize_lt_pow b
  have ha1 := varintSize_pos1 a
  have hb1 := varintSize_pos1 b
  have pa : 128 ≤ 128 ^ varintSize a := by
    have := Nat.pow_le_pow_right (show 128 > 0 by decide) ha1; simpa using this
  have pb : 128 ≤ 128 ^ varintSize b := by
    have := Nat.pow_le_pow_right (show 128 > 0 by decide) hb1; simpa using this
  have hxy : 128 ^ varintSize a + 128 ^ varintSize b ≤ 128 ^ varintSize a * 128 ^ varintSize b := by
    rcases Nat.le_total (128 ^ varintSize a) (128 ^ varintSize b) with h | h
    · have := Nat.mul_le_mul_right (128 ^ varintSize b) (show 2 ≤ 128 ^ varintSize a by omega)
      omega
    · have := Nat.mul_le_mul_left (128 ^ varintSize a) (show 2 ≤ 128 ^ varintSize b by omega)
      omega
  obtain ⟨k, hk⟩ : ∃ k, varintSize a + varintSize b = k + 1 := ⟨varintSize a + varintSize b - 1, by omega⟩
  rw [hk]
  apply varintSize_le_of_lt128
  rw [← hk, Nat.pow_add]
  omega

theorem varintSize_ofNat_le (n : Nat) : varintSize (uint.Z (BitVec.ofNat 64 n)).toNat ≤ varintSize n := by
  apply varintSize_mono
  show uint.nat (BitVec.ofNat 64 n) ≤ n
  simp only [uint.nat, BitVec.toNat_ofNat]
  exact Nat.mod_le _ _

/-! ## What `Wire.decode` reads re-encodes to at most its input -/

theorem tag_length_pos (num wt : Nat) : 1 ≤ (Wire.tag num wt).length := by
  have := Wire.tag_ne_nil num wt
  cases h : Wire.tag num wt with
  | nil => exact absurd h this
  | cons _ _ => simp

/-- A known value read: its wire type, and its minimal re-encoding no longer than what was read. -/
theorem readKnown_size {wt : Nat} {bs r : List w8} {v : Wire.FVal} (h : Wire.readKnown wt bs = some (v, r)) :
    v.wt = wt ∧ v.payload.length + r.length ≤ bs.length := by
  by_cases h0 : wt = 0
  · subst h0
    simp only [Wire.readKnown] at h
    cases hv : Wire.readVarint bs with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨x, r'⟩ := p
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := (readVarint_size hv).1
      exact ⟨rfl, by simpa [Wire.FVal.payload, varintSize] using this⟩
  by_cases h1 : wt = 1
  · subst h1
    simp only [Wire.readKnown] at h
    cases hv : Wire.readFixed 8 bs with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨x, r'⟩ := p
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hk, -, hr⟩ := Wire.readFixed_some hv
      subst hr
      refine ⟨rfl, ?_⟩
      simp only [Wire.FVal.payload, Wire.fixedLE_length, List.length_drop]
      omega
  by_cases h2 : wt = 2
  · subst h2
    simp only [Wire.readKnown] at h
    cases hv : Wire.readLen bs with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨m, r0, hv0, hm, hb, hr⟩ := Wire.readLen_some hv
      subst hb hr
      have := (readVarint_size hv0).1
      refine ⟨rfl, ?_⟩
      simp only [Wire.FVal.payload, List.length_append, List.length_take, List.length_drop]
      have hmin : min m r0.length = m := Nat.min_eq_left hm
      rw [hmin]
      simp only [varintSize] at this
      omega
  by_cases h5 : wt = 5
  · subst h5
    simp only [Wire.readKnown] at h
    cases hv : Wire.readFixed 4 bs with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨x, r'⟩ := p
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hk, -, hr⟩ := Wire.readFixed_some hv
      subst hr
      refine ⟨rfl, ?_⟩
      simp only [Wire.FVal.payload, Wire.fixedLE_length, List.length_drop]
      omega
  · unfold Wire.readKnown at h
    split at h <;> simp_all

/-- **`Wire.decode`'s loop reads no more than it re-encodes to.** -/
theorem decodeLoop_size (s : FieldSchema) : ∀ (fuel : Nat) (bs : List w8) (ks : List (Nat × Wire.FVal))
    (uf : List w8), Wire.decodeLoop s fuel bs = some (ks, uf) →
    (Wire.encFields ks).length + uf.length ≤ bs.length := by
  intro fuel
  induction fuel with
  | zero => intro bs ks uf h; simp [Wire.decodeLoop] at h
  | succ fuel ih =>
    intro bs ks uf h
    rw [Wire.decodeLoop] at h
    by_cases hne : bs = []
    · simp only [hne, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Wire.encFields]
    simp only [hne, ite_false] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      obtain ⟨tg, hbs, htv, htval⟩ := Wire.readTag_inv ht
      have htg := varintSize_val_le tg
      rw [htval] at htg
      have htl : 1 ≤ tg.length := htv.1
      have htag : (Wire.tag num wt).length ≤ tg.length := by
        simp only [Wire.tag]
        simp only [varintSize] at htg
        omega
      split at h
      · cases h
      split at h
      · cases hk : Wire.readKnown wt r with
        | none => simp [hk] at h
        | some p =>
          obtain ⟨v, r'⟩ := p
          simp only [hk] at h
          cases hd : Wire.decodeLoop s fuel r' with
          | none => simp [hd] at h
          | some p2 =>
            obtain ⟨ks', uf'⟩ := p2
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ih r' ks' uf' hd
            obtain ⟨hw, hp⟩ := readKnown_size hk
            simp only [Wire.encFields, Wire.record, List.length_append]
            rw [hw, hbs, List.length_append]
            omega
      · cases hs : Wire.skip (r.length + 1) 10001 num wt r with
        | none => simp [hs] at h
        | some r' =>
          simp only [hs] at h
          cases hd : Wire.decodeLoop s fuel r' with
          | none => simp [hd] at h
          | some p2 =>
            obtain ⟨ks', uf'⟩ := p2
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ih r' ks' uf' hd
            have hsuf := Wire.skip_suffix _ _ _ _ _ _ hs
            simp only [List.length_append, List.length_take]
            rw [hbs, List.length_append]
            omega

theorem decode_size {s : FieldSchema} {bs : List w8} {ks : List (Nat × Wire.FVal)} {uf : List w8}
    (h : Wire.decode s bs = some (ks, uf)) : (Wire.encFields ks).length + uf.length ≤ bs.length :=
  decodeLoop_size s _ bs ks uf h

end EtcdGrove
end Perennial

/-
**A decoded `walpb.Record` is no bigger than its bytes** (#37 S3c-generic, 2026-12-03): `recSize
(recDecodeC bs) ≤ bs.length` (`recDecodeC_size`), the bound `proto.UnmarshalPb.spec` states
(`size c ≤ 2 * bs.length`), for `PbCodecOk` at `walpb.Record` (`PbRecordCodecOk.lean`). Each record the
decoder reads adds to the record's size at most the bytes it consumed: a known field is re-encoded
minimally (a minimal varint is no longer than any varint of the same value, `varintSize_val_le`) and
replaces the field's previous value; an unknown one is kept as read, its tag re-encoded minimally.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace WalEnc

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

/-- **One record**: the record's size grows by at most the bytes it consumed. -/
theorem recStep_size {c c1 : RecC} {num wt : Nat} {r r1 : List w8}
    (h : recStep c num wt r = some (c1, r1)) :
    recSize c1 + r1.length ≤ recSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rcases c with ⟨t, k, d, u⟩
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [recStep_typ] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hu : uint.nat (BitVec.ofNat 64 x) = x := by
          simp only [uint.nat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
        simp only [recSize, hu]
        cases t <;> omega
    · rw [recStep_crc] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hu : uint.nat (BitVec.ofNat 32 x) ≤ x := by
          simp only [uint.nat, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
        have := varintSize_mono x _ hu
        simp only [recSize]
        cases k <;> omega
    · rw [recStep_data] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        simp only [recSize, List.length_take, List.length_drop]
        have : min m r0.length = m := by omega
        rw [this]
        cases d <;> omega
  · rw [recStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [recSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a record**: its size grows by at most the input's length. -/
theorem recDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : RecC), bs.length ≤ n →
    recDecodeInto c bs = some c' → recSize c' ≤ recSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [recDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [recDecodeInto_nil] at h
      cases h; simp
    rw [recDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : recStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := recStep_size hst
        have hsuf := (recStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s record is no bigger than its bytes.** -/
theorem recDecodeC_size {bs : List w8} {c : RecC} (h : recDecodeC bs = some c) :
    recSize c ≤ bs.length := by
  have := recDecodeInto_size bs.length bs recEmpty c (Nat.le_refl _) h
  simpa [recSize, recEmpty] using this

/-- A record's data is no longer than its encoding. -/
theorem recData_le_size (c : RecC) (d : List w8) (h : c.data = some d) : d.length ≤ recSize c := by
  rcases c with ⟨t, k, d', u⟩
  simp only at h
  subst h
  simp only [recSize]
  omega

end WalEnc

end EtcdGrove
end Perennial

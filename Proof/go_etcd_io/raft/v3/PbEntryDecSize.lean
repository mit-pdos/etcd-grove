/-
**A decoded `raftpb.Entry` is at most twice its bytes** (#37 S3d, 2026-12-03): `entrySize c ≤ 2 *
bs.length` for `entDecodeC bs = some c` (`entDecodeC_size`), the bound `proto.UnmarshalPb.spec` states,
for `PbCodecOk` at `raftpb.Entry` (`PbEntryCodecOk.lean`). Each record the decoder reads adds to the
entry's size at most twice the bytes it consumed: a scalar is re-encoded minimally (a minimal varint is
no longer than any varint of the same value, `varintSize_val_le`, `WireSize.lean`) and replaces the
field's previous value; `Data` and an unknown field are kept as read. The factor 2 is the `Type`
field's: an `int32` enum is re-encoded sign-extended to 64 bits, so a negative one, read from a
varint of at least 5 bytes (its low 32 bits are at least `2^31`), takes 10 (`enumSize_le`).
(`walpb.Record`'s decoded size is at most its bytes, `PbRecordDecSize.lean`: it has no enum.)
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryDec
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

theorem varintSize_two_pow_31 : varintSize (2 ^ 31) = 5 := by
  simp only [varintSize]
  rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_lt128 (by decide)]
  rfl

theorem varintSize_lt_two_pow_64 (n : Nat) (h : n < 2 ^ 64) : varintSize n ≤ 10 := by
  have hm := varintSize_mono (2 ^ 64 - 1) n (by omega)
  have : varintSize (2 ^ 64 - 1) = 10 := by
    simp only [varintSize]
    rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_lt128 (by decide)]
    rfl
  omega

/-- **An enum's re-encoding is at most twice the varint it was read from**: the low 32 bits of `x`,
sign-extended to 64 bits (`entrySize`'s `Type`), as a minimal varint. -/
theorem enumSize_le (x : Nat) :
    varintSize (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat ≤ 2 * varintSize x := by
  have hx1 := varintSize_pos1 x
  by_cases h : (BitVec.ofNat 32 x : w32).toNat < 2 ^ 31
  · have hv : (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat =
        (BitVec.ofNat 32 x : w32).toNat := by
      have hi : (BitVec.ofNat 32 x : w32).toInt = ((BitVec.ofNat 32 x : w32).toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      simp only [sint.Z, uint.Z, W64, hi]
      simp only [BitVec.toNat_ofInt]
      omega
    rw [hv]
    have : (BitVec.ofNat 32 x : w32).toNat ≤ x := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    have := varintSize_mono x _ this
    omega
  · have hx : 2 ^ 31 ≤ x := by
      simp only [BitVec.toNat_ofNat] at h
      have := Nat.mod_le x (2 ^ 32)
      omega
    have h5 := varintSize_mono x _ hx
    rw [varintSize_two_pow_31] at h5
    have h10 := varintSize_lt_two_pow_64 (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat
      (by simp only [uint.Z]; have := (W64 (sint.Z (BitVec.ofNat 32 x : w32))).isLt; omega)
    omega

/-- **One record**: the entry's size grows by at most twice the bytes it consumed. -/
theorem entDecStep_size {c c1 : EntryC} {num wt : Nat} {r r1 : List w8}
    (h : entDecStep c num wt r = some (c1, r1)) :
    entrySize c1 + 2 * r1.length ≤ entrySize c + 2 * varintSize (num * 8 + wt) + 2 * r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rcases c with ⟨tm, ix, ty, d, u⟩
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) ∨ (num = 4 ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [entDecStep_type] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, -⟩ := readVarint_size hv
        have := enumSize_le x
        simp only [entrySize, optVarintSize, Option.map]
        cases ty <;> simp only <;> omega
    · rw [entDecStep_term] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hu : (uint.Z (BitVec.ofNat 64 x)).toNat = x := by
          simp only [uint.Z, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hx]; simp
        simp only [entrySize, optVarintSize, Option.map, hu]
        cases tm <;> simp only <;> omega
    · rw [entDecStep_index] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hu : (uint.Z (BitVec.ofNat 64 x)).toNat = x := by
          simp only [uint.Z, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hx]; simp
        simp only [entrySize, optVarintSize, Option.map, hu]
        cases ix <;> simp only <;> omega
    · rw [entDecStep_data] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        simp only [entrySize, List.length_take, List.length_drop]
        have : min m r0.length = m := by omega
        rw [this]
        cases d <;> simp only <;> omega
  · rw [entDecStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [entrySize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into an entry**: its size grows by at most twice the input's length. -/
theorem entDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : EntryC), bs.length ≤ n →
    entDecodeInto c bs = some c' → entrySize c' ≤ entrySize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [entDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [entDecodeInto_nil] at h
      cases h; simp
    rw [entDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : entDecStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := entDecStep_size hst
        have hsuf := (entDecStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s entry is at most twice its bytes.** -/
theorem entDecodeC_size {bs : List w8} {c : EntryC} (h : entDecodeC bs = some c) :
    entrySize c ≤ 2 * bs.length := by
  have := entDecodeInto_size bs.length bs entEmpty c (Nat.le_refl _) h
  simpa [entrySize, entEmpty, optVarintSize] using this

/-- **`proto.Unmarshal` decodes an entry's encoding back to it** (when its unknown fields are as the
decoder leaves them and its data fits). -/
theorem entDecodeC_enc (c : EntryC) (hu : ufWire entrySchema c.uf)
    (hd : ∀ d, c.data = some d → d.length < 2 ^ 64) : entDecodeC (entryEncC c) = some c := by
  rw [entDecodeC, entDecodeInto, entryEncC, entryEncRaw,
    Wire.decode_encode (entryRecs_ok c.type c.term c.index c.data hd) hu]
  rcases c with ⟨tm, ix, ty, d, u⟩
  cases ty <;> cases tm <;> cases ix <;> cases d <;>
    simp [entryRecs, Wire.optF, entMerge, entApplyK, entEmpty, Wire.lastVarint, Wire.lastLen,
      ofNat_enumVarint]

/-- An entry's data is no longer than its encoding. -/
theorem entData_le_enc (c : EntryC) (d : List w8) (h : c.data = some d) :
    d.length ≤ (entryEncC c).length := by
  rcases c with ⟨tm, ix, ty, d', u⟩
  simp only at h
  subst h
  unfold entryEncC entryEncRaw
  rw [Wire.encode_length, entryRecs_length]
  simp only
  omega

end pure

end EtcdGrove
end Perennial

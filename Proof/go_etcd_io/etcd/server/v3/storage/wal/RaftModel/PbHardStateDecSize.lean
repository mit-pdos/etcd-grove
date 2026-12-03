/-
**A decoded `raftpb.HardState` is at most its bytes** (#37 S5, 2026-12-03): `hsSize c ≤ bs.length` for
`hsDecodeC bs = some c` (`hsDecodeC_size`), hence the bound `2 * bs.length` that `PbCodecOk`'s
`PbModelUnmarshal` states (`PbHardStateCodecOk.lean`). Each record the decoder reads adds to the hard
state's size at most the bytes it consumed: a scalar (a `uint64`) is re-encoded minimally (a minimal
varint is no longer than any varint of the same value, `varintSize_val_le`, `WireSize.lean`) and
replaces the field's previous value; an unknown field is kept as read. As `walpb.Record`'s
(`PbRecordDecSize.lean`; `raftpb.Entry`'s is twice its bytes, for its enum, `PbEntryDecSize.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateEnc
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- A hard state's size over its fields (`hsSizeR`, which is `hsSize`: `hsSize_eq_R`). -/
abbrev hsSz (c : WalHsC) : Nat := hsSizeR c.term c.vote c.commit c.uf

/-- **One record**: the hard state's size grows by at most the bytes it consumed. -/
theorem hsDecStep_size {c c1 : WalHsC} {num wt : Nat} {r r1 : List w8}
    (h : hsDecStep c num wt r = some (c1, r1)) :
    hsSz c1 + r1.length ≤ hsSz c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rcases c with ⟨tm, vt, cm, u⟩
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hsDecStep_term] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hu : uint.nat (BitVec.ofNat 64 x) = x := by
          simp only [uint.nat, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hx]
        simp only [hsSz, hsSizeR, optVarintSize, Option.map, hu]
        cases tm <;> simp only <;> omega
    · rw [hsDecStep_vote] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hu : uint.nat (BitVec.ofNat 64 x) = x := by
          simp only [uint.nat, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hx]
        simp only [hsSz, hsSizeR, optVarintSize, Option.map, hu]
        cases vt <;> simp only <;> omega
    · rw [hsDecStep_commit] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hu : uint.nat (BitVec.ofNat 64 x) = x := by
          simp only [uint.nat, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hx]
        simp only [hsSz, hsSizeR, optVarintSize, Option.map, hu]
        cases cm <;> simp only <;> omega
  · rw [hsDecStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [hsSz, hsSizeR, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a hard state**: its size grows by at most the input's length. -/
theorem hsDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : WalHsC), bs.length ≤ n →
    hsDecodeInto c bs = some c' → hsSz c' ≤ hsSz c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [hsDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [hsDecodeInto_nil] at h
      cases h; simp
    rw [hsDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : hsDecStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := hsDecStep_size hst
        have hsuf := (hsDecStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s hard state is at most its bytes.** -/
theorem hsDecodeC_size {bs : List w8} {c : WalHsC} (h : hsDecodeC bs = some c) :
    hsSize c ≤ bs.length := by
  have := hsDecodeInto_size bs.length bs hsEmpty c (Nat.le_refl _) h
  rw [hsSize_eq_R]
  simpa [hsSz, hsSizeR, hsEmpty, optVarintSize] using this

end pure

end EtcdGrove
end Perennial

/-
**A minimal varint is no longer than what a decoder read** (#37, 2026-12-03): the generic varint-size
facts the decoded-size bounds of `PbCodecOk`'s `PbModelUnmarshal` conjunct rest on (`size c ≤ 2 *
bs.length`): `walpb.Record`'s (`PbRecordDecSize.lean`, where they were first proved) and
`raftpb.Entry`'s (`Proof/go_etcd_io/raft/v3/PbEntryDecSize.lean`). Pure.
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

end EtcdGrove
end Perennial

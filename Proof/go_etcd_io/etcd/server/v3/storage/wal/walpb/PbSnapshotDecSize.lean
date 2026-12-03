/-
**A decoded `walpb.Snapshot` is at most twice its bytes** (#37 S5, 2026-12-03): `walSnapSize c ≤ 2 *
bs.length` for `wsnapDecodeC bs = some c` (`wsnapDecodeC_size`), the bound `PbCodecOk`'s
`PbModelUnmarshal` states (`PbSnapshotCodecOk.lean`).

The decoder (`wsnapDecodeInto`, `PbSnapshotDecCore.lean`) is `Wire.lean`'s `decode` (the known records and
the unknown fields) folded into the snapshot, the conf state's bytes decoded the same way (raft's
`csDecodeInto`). So (the first two moved on 2026-12-03, names unchanged, to `proto/WireSize.lean` and raft's
`PbConfStateDecSize.lean`, which raft's `Message` decoder's bound uses too):

- `decode_size`: what `Wire.decode` reads re-encodes (`Wire.encode`) to at most its input: a tag and a
  varint are re-encoded minimally (`varintSize_val_le`), a fixed value and a length-delimited one's bytes as
  read, an unknown field as read after its minimal tag;
- `csDecodeInto_size`: each record adds to the conf state's size at most twice its re-encoded length: a
  `uint64` element a tag and its minimal varint, a packed list one byte of tag per element besides each
  element's varint (hence the 2, `packedVarints_size`), `AutoLeave` 2 bytes;
- `wsnapApplyK_size`: so does each record to the snapshot's: `Index`/`Term` replaced, a conf state record
  merged into the conf state, whose length prefix grows by at most the record's own (`varintSize_add_le`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotEnc
public import Proof.go_etcd_io.raft.v3.PbConfStateDecSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 PbDec WalEnc

section pure
variable [GooseExts]

/-! ## The snapshot -/

theorem lastVarint12_le (num : Nat) (v : Wire.FVal) :
    lvSize (Wire.lastVarint [(num, v)] 1) + lvSize (Wire.lastVarint [(num, v)] 2) ≤
      (Wire.tag num v.wt).length + v.payload.length := by
  have ht := tag_length_pos num v.wt
  cases v with
  | varint n =>
    simp only [Wire.FVal.payload] at ht ⊢
    by_cases h1 : num = 1
    · subst h1
      simp only [Wire.lastVarint, List.filterMap_cons, List.filterMap_nil, ite_true,
        show ¬ (1 = 2) from by decide, ite_false, List.getLast?_singleton, List.getLast?_nil, lvSize,
        varintSize]
      omega
    by_cases h2 : num = 2
    · subst h2
      simp only [Wire.lastVarint, List.filterMap_cons, List.filterMap_nil, ite_true,
        show ¬ (2 = 1) from by decide, ite_false, List.getLast?_singleton, List.getLast?_nil, lvSize,
        varintSize]
      omega
    · simp only [Wire.lastVarint, List.filterMap_cons, List.filterMap_nil, h1, h2, ite_false,
        List.getLast?_nil, lvSize]
      omega
  | i64 n => simp [Wire.lastVarint, lvSize]
  | len bs => simp [Wire.lastVarint, lvSize]
  | i32 n => simp [Wire.lastVarint, lvSize]

/-- **One record into a snapshot**: its size grows by at most twice the record's length. -/
theorem wsnapApplyK_size {cd : Nat} {c c' : WalSnapC} {p : Nat × Wire.FVal}
    (h : wsnapApplyK cd c p = some c') :
    walSnapSize c' ≤ walSnapSize c + 2 * (Wire.record p.1 p.2).length ∧ c'.uf = c.uf := by
  obtain ⟨num, v⟩ := p
  have ht := tag_length_pos num v.wt
  have hrl : (Wire.record num v).length = (Wire.tag num v.wt).length + v.payload.length := by
    simp [Wire.record]
  rw [hrl]
  simp only [wsnapApplyK] at h
  split at h
  · rename_i h3
    subst h3
    cases v with
    | len bs =>
      simp only at h
      split at h
      · cases h
      cases hcs : csDecodeInto (c.csC.getD csEmpty) bs with
      | none => simp [hcs] at h
      | some cs =>
        simp only [hcs, Option.map_some, Option.some.injEq] at h
        subst h
        have hsz := csDecodeInto_size hcs
        have htag : (Wire.tag 3 2).length = 1 := Wire.tag_length_small 3 2 (by decide)
        refine ⟨?_, rfl⟩
        rw [walSnapSize_eq, walSnapSize_eq]
        simp only [WalSnapC.csC, Option.map_some, WalCsC.toCSC_ofCSC, Wire.FVal.wt, htag,
          Wire.FVal.payload, List.length_append] at hsz ⊢
        rcases hc : c.confState with _ | w
        · simp only [hc, Option.map_none, Option.getD_none] at hsz ⊢
          have : csSize csEmpty = 0 := rfl
          have := lenSize_new (csSize cs) bs.length (by omega)
          simp only [varintSize] at this
          omega
        · simp only [hc, Option.map_some, Option.getD_some] at hsz ⊢
          have := lenSize_grow (csSize w.toCSC) (csSize cs) bs.length hsz
          simp only [varintSize] at this
          omega
    | varint n => simp only [Option.some.injEq] at h; subst h; exact ⟨by omega, rfl⟩
    | i64 n => simp only [Option.some.injEq] at h; subst h; exact ⟨by omega, rfl⟩
    | i32 n => simp only [Option.some.injEq] at h; subst h; exact ⟨by omega, rfl⟩
  · rename_i h3
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, rfl⟩
    have hi := optW64Size_or (Wire.lastVarint [(num, v)] 1) c.index
    have ht2 := optW64Size_or (Wire.lastVarint [(num, v)] 2) c.term
    have hl := lastVarint12_le num v
    rw [walSnapSize_eq, walSnapSize_eq]
    simp only [WalSnapC.csC]
    omega

theorem foldlM_wsnapApplyK_size (cd : Nat) : ∀ (ks : List (Nat × Wire.FVal)) (c c' : WalSnapC),
    ks.foldlM (wsnapApplyK cd) c = some c' →
    walSnapSize c' ≤ walSnapSize c + 2 * (Wire.encFields ks).length ∧ c'.uf = c.uf := by
  intro ks
  induction ks with
  | nil =>
    intro c c' h
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | cons p ks ih =>
    intro c c' h
    rw [List.foldlM_cons] at h
    cases hc : wsnapApplyK cd c p with
    | none => simp [hc] at h
    | some c1 =>
      simp only [hc] at h
      obtain ⟨h1, h1u⟩ := ih c1 c' h
      obtain ⟨h2, h2u⟩ := wsnapApplyK_size hc
      refine ⟨?_, by rw [h1u, h2u]⟩
      simp only [Wire.encFields, List.length_append]
      omega

/-- **`proto.Unmarshal`'s snapshot is at most twice its bytes.** -/
theorem wsnapDecodeC_size {bs : List w8} {c : WalSnapC} (h : wsnapDecodeC bs = some c) :
    walSnapSize c ≤ 2 * bs.length := by
  unfold wsnapDecodeC wsnapDecodeInto at h
  cases hd : Wire.decode walSnapSchema bs with
  | none => simp [hd] at h
  | some pr =>
    obtain ⟨ks, uf⟩ := pr
    simp only [hd, Option.bind_some] at h
    cases hf : ks.foldlM (wsnapApplyK 9999) wsnapEmpty with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h1u⟩ := foldlM_wsnapApplyK_size 9999 ks wsnapEmpty c1 hf
      have h2 := decode_size hd
      have h0 : walSnapSize wsnapEmpty = 0 := by
        rw [walSnapSize_eq]; simp [wsnapEmpty, WalSnapC.csC, optW64Size, optVarintSize]
      rw [walSnapSize_eq] at h1 ⊢
      simp only [wsnapEmpty, List.nil_append] at h1u ⊢
      simp only [h1u, List.length_nil, WalSnapC.csC] at h1 ⊢
      omega

end pure

end EtcdGrove
end Perennial

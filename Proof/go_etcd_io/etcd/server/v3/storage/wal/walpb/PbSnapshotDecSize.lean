/-
**A decoded `walpb.Snapshot` is at most twice its bytes** (#37 S5, 2026-12-03): `walSnapSize c ≤ 2 *
bs.length` for `wsnapDecodeC bs = some c` (`wsnapDecodeC_size`), the bound `PbCodecOk`'s
`PbModelUnmarshal` states (`PbSnapshotCodecOk.lean`).

The decoder (`wsnapDecodeInto`, `PbSnapshotDecCore.lean`) is `Wire.lean`'s `decode` (the known records and
the unknown fields) folded into the snapshot, the conf state's bytes decoded the same way (raft's
`csDecodeInto`). So:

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
public import Proof.google_golang_org.protobuf.proto.WireSize
public import Proof.google_golang_org.protobuf.proto.WireRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 PbDec WalEnc

section pure
variable [GooseExts]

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

/-! ## The conf state -/

theorem repW64Size_append (xs ys : List w64) : repW64Size (xs ++ ys) = repW64Size xs + repW64Size ys := by
  simp [repW64Size, List.map_append, List.sum_append]

/-- Packed varints: each one byte of tag and its minimal varint, at most twice what was read. -/
theorem packedVarints_size : ∀ (fuel : Nat) (bs : List w8) (ns : List Nat),
    packedVarints fuel bs = some ns → repW64Size (ns.map (BitVec.ofNat 64)) ≤ 2 * bs.length := by
  intro fuel
  induction fuel with
  | zero => intro bs ns h; simp [packedVarints] at h
  | succ fuel ih =>
    intro bs ns h
    rw [packedVarints] at h
    by_cases hne : bs = []
    · simp only [hne, ite_true, Option.some.injEq] at h
      subst h
      simp [repW64Size]
    simp only [hne, ite_false] at h
    cases hv : Wire.readVarint bs with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨v, r⟩ := p
      simp only [hv] at h
      cases hp : packedVarints fuel r with
      | none => simp [hp] at h
      | some ns' =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        subst h
        have h1 := ih r ns' hp
        have h2 := (readVarint_size hv).1
        have h3 := varintSize_ofNat_le v
        have h4 := varintSize_pos1 v
        have e : repW64Size ((v :: ns').map (BitVec.ofNat 64)) =
            (1 + varintSize (uint.Z (BitVec.ofNat 64 v)).toNat) + repW64Size (ns'.map (BitVec.ofNat 64)) := by
          simp [repW64Size]
        rw [e]
        omega

theorem csRep_size {xs ys : List w64} {v : Wire.FVal} (h : csRep xs v = some ys) :
    repW64Size ys ≤ repW64Size xs + 2 * v.payload.length := by
  cases v with
  | varint n =>
    simp only [csRep, Option.some.injEq] at h
    subst h
    rw [repW64Size_append]
    have h3 := varintSize_ofNat_le n
    have h4 := varintSize_pos1 n
    simp only [repW64Size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Wire.FVal.payload]
    simp only [varintSize] at h3 h4 ⊢
    omega
  | len bs =>
    simp only [csRep] at h
    cases hp : packedVarints (bs.length + 1) bs with
    | none => simp [hp] at h
    | some ns =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      subst h
      rw [repW64Size_append]
      have := packedVarints_size _ _ _ hp
      simp only [Wire.FVal.payload, List.length_append]
      omega
  | i64 n => simp only [csRep, Option.some.injEq] at h; subst h; omega
  | i32 n => simp only [csRep, Option.some.injEq] at h; subst h; omega

theorem optBoolSize_le (o : Option Bool) : optBoolSize o ≤ 2 := by cases o <;> simp [optBoolSize]

/-- **One record into a conf state**: its size grows by at most twice the record's length. -/
theorem csApplyK_size {c c' : CSC} {p : Nat × Wire.FVal} (h : csApplyK c p = some c') :
    csSize c' ≤ csSize c + 2 * (Wire.record p.1 p.2).length ∧ c'.uf = c.uf := by
  obtain ⟨num, v⟩ := p
  have ht := tag_length_pos num v.wt
  have hrl : (Wire.record num v).length = (Wire.tag num v.wt).length + v.payload.length := by
    simp [Wire.record]
  rw [hrl]
  simp only [csApplyK] at h
  split at h
  · cases hr : csRep c.voters v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  split at h
  · cases hr : csRep c.learners v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  split at h
  · cases hr : csRep c.votersOutgoing v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  split at h
  · cases hr : csRep c.learnersNext v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  · simp only [Option.some.injEq] at h
    subst h
    have h1 := optBoolSize_le (((Wire.lastVarint [(num, v)] 5).map (· != 0)).or c.autoLeave)
    have h2 := optBoolSize_le c.autoLeave
    refine ⟨?_, rfl⟩
    simp only [csSize]
    omega

theorem foldlM_csApplyK_size : ∀ (ks : List (Nat × Wire.FVal)) (c c' : CSC),
    ks.foldlM csApplyK c = some c' →
    csSize c' ≤ csSize c + 2 * (Wire.encFields ks).length ∧ c'.uf = c.uf := by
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
    cases hc : csApplyK c p with
    | none => simp [hc] at h
    | some c1 =>
      simp only [hc] at h
      obtain ⟨h1, h1u⟩ := ih c1 c' h
      obtain ⟨h2, h2u⟩ := csApplyK_size hc
      refine ⟨?_, by rw [h1u, h2u]⟩
      simp only [Wire.encFields, List.length_append]
      omega

/-- **Decoding into a conf state**: its size grows by at most twice the input's length. -/
theorem csDecodeInto_size {c c' : CSC} {bs : List w8} (h : csDecodeInto c bs = some c') :
    csSize c' ≤ csSize c + 2 * bs.length := by
  unfold csDecodeInto at h
  cases hd : Wire.decode csSchema bs with
  | none => simp [hd] at h
  | some pr =>
    obtain ⟨ks, uf⟩ := pr
    simp only [hd, Option.bind_some] at h
    cases hf : ks.foldlM csApplyK c with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h1u⟩ := foldlM_csApplyK_size ks c c1 hf
      have h2 := decode_size hd
      simp only [csSize, List.length_append] at h1 ⊢
      rw [h1u] at h1
      omega

/-! ## The snapshot -/

/-- A scalar record's re-encoded size, if any. -/
def lvSize : Option Nat → Nat
  | none => 0
  | some n => 1 + varintSize n

theorem optW64Size_or (o : Option Nat) (old : Option w64) :
    optW64Size ((o.map (BitVec.ofNat 64)).or old) ≤ optW64Size old + lvSize o := by
  cases o with
  | none => simp only [Option.map_none, Option.or, lvSize]; omega
  | some n =>
    have := varintSize_ofNat_le n
    cases old <;> simp only [Option.or, optW64Size, optVarintSize, Option.map, lvSize] <;> omega

/-- At most one of `Index`, `Term` is written by a record, a varint record of its number. -/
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

theorem lenSize_grow (o n L : Nat) (h : n ≤ o + 2 * L) :
    lenSize n ≤ lenSize o + 2 * (1 + varintSize L + L) := by
  have h1 := varintSize_mono (o + (L + L)) n (by omega)
  have h2 := varintSize_add_le o (L + L)
  have h3 := varintSize_add_le L L
  simp only [lenSize]
  omega

theorem lenSize_new (n L : Nat) (h : n ≤ 2 * L) : lenSize n ≤ 2 * (1 + varintSize L + L) := by
  have h1 := varintSize_mono (L + L) n (by omega)
  have h3 := varintSize_add_le L L
  simp only [lenSize]
  omega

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

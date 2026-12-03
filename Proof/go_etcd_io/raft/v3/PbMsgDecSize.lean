/-
**A decoded `raftpb.Message` is at most twice its bytes** (#37 S5, 2026-12-03): for `msgDecodeC bs = some t`,
`t.f.size + 2 * t.resps.length ≤ 2 * bs.length` (`msgDecodeC_size`), so the registered instance's decoded
content (its responses blank, `MsgC.blank`, each of size 2 with its length prefix) has `msgSize ≤ 2 * bs.length`
(`msgSize_blankResps`), the bound `PbCodecOk`'s `PbModelUnmarshal` conjunct states at `pbMessageC` (rafthttp's
`PbMessageCodecOk.lean`). As walpb `Snapshot`'s (`PbSnapshotDecSize.lean`): each record the decoder reads adds
to the size at most twice its re-encoded length (`decode_size`, `WireSize.lean`):

- `csDecodeInto_size`, `lenSize_grow`, ... (`PbConfStateDecSize.lean`): a conf state's;
- `smDecodeInto_size`, `snapDecodeInto_size`: a metadata's, a snapshot's, merging (a nested level's length prefix
  grows by at most the record's own, `lenSize_grow`);
- `msgScal_size`: a scalar or `Context` record changes at most one field (`scal_sum_le`), an enum's re-encoding at
  most twice its varint (`enumSize_le`, `PbEntryDecSize.lean`); `msgApplyKW_size`: an entry adds at most twice
  its record (`entDecodeC_size`), the snapshot is merged, a response counts 2, whatever its content.
-/
module

public import Proof.go_etcd_io.raft.v3.PbDecRaw
public import Proof.go_etcd_io.raft.v3.PbConfStateDecSize
public import Proof.go_etcd_io.raft.v3.PbEntryDecSize
public import Proof.go_etcd_io.raft.v3.PbContentOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 PbDec

section pure
variable [GooseExts]

/-! ## One record's scalar or length-delimited value -/

/-- A length-delimited record's re-encoded size, if any. -/
def llSize : Option (List w8) → Nat
  | none => 0
  | some bs => lenSize bs.length

theorem lvSize_lastVarint_single (num : Nat) (v : Wire.FVal) (k : Nat) :
    lvSize (Wire.lastVarint [(num, v)] k) = if num = k then lvSize (FVal.asVarint v) else 0 := by
  by_cases h : num = k <;> cases v <;> simp [Wire.lastVarint, FVal.asVarint, lvSize, h]

theorem llSize_lastLen_single (num : Nat) (v : Wire.FVal) (k : Nat) :
    llSize (Wire.lastLen [(num, v)] k) = if num = k then llSize (FVal.asLen v) else 0 := by
  by_cases h : num = k <;> cases v <;> simp [Wire.lastLen, FVal.asLen, llSize, h]

/-- A record's value re-encoded, as a varint or as a length-delimited value: at most the record. -/
theorem asVal_size_le (num : Nat) (v : Wire.FVal) :
    lvSize (FVal.asVarint v) + llSize (FVal.asLen v) ≤ (Wire.tag num v.wt).length + v.payload.length := by
  have ht := tag_length_pos num v.wt
  cases v with
  | varint n => simp only [FVal.asVarint, FVal.asLen, lvSize, llSize, Wire.FVal.payload, varintSize]; omega
  | len bs =>
    simp only [FVal.asVarint, FVal.asLen, lvSize, llSize, lenSize, Wire.FVal.payload, List.length_append,
      varintSize]
    omega
  | i64 n => simp [FVal.asVarint, FVal.asLen, lvSize, llSize]
  | i32 n => simp [FVal.asVarint, FVal.asLen, lvSize, llSize]

/-- At most one of a message's scalar fields (and `Context`) is written by a record. -/
theorem scal_sum_le (num X Y R : Nat) (h : X + Y ≤ R) :
    2 * (if num = 1 then X else 0) + (if num = 2 then X else 0) + (if num = 3 then X else 0) +
      (if num = 4 then X else 0) + (if num = 5 then X else 0) + (if num = 6 then X else 0) +
      (if num = 8 then X else 0) + (if num = 13 then X else 0) + (if num = 10 then X else 0) +
      (if num = 11 then X else 0) + (if num = 12 then Y else 0) ≤ 2 * R := by
  by_cases h1 : num = 1
  · subst h1; simp; omega
  by_cases h2 : num = 2
  · subst h2; simp; omega
  by_cases h3 : num = 3
  · subst h3; simp; omega
  by_cases h4 : num = 4
  · subst h4; simp; omega
  by_cases h5 : num = 5
  · subst h5; simp; omega
  by_cases h6 : num = 6
  · subst h6; simp; omega
  by_cases h8 : num = 8
  · subst h8; simp; omega
  by_cases h13 : num = 13
  · subst h13; simp; omega
  by_cases h10 : num = 10
  · subst h10; simp; omega
  by_cases h11 : num = 11
  · subst h11; simp; omega
  by_cases h12 : num = 12
  · subst h12; simp; omega
  simp [h1, h2, h3, h4, h5, h6, h8, h13, h10, h11, h12]

theorem optEnumSize_or (o : Option Nat) (old : Option raftpb.MessageType) :
    optVarintSize ((((o.map (BitVec.ofNat 32)).or old).map fun t => (uint.Z (W64 (sint.Z t))).toNat)) ≤
      optVarintSize (old.map fun t => (uint.Z (W64 (sint.Z t))).toNat) + 2 * lvSize o := by
  cases o with
  | none => simp only [Option.map_none, Option.or, lvSize]; omega
  | some n =>
    have := enumSize_le n
    cases old <;> simp only [Option.or, Option.map, optVarintSize, lvSize] <;> omega

theorem optBoolSize_or (o : Option Nat) (old : Option Bool) :
    optBoolSize ((o.map (· != 0)).or old) ≤ optBoolSize old + lvSize o := by
  cases o with
  | none => simp only [Option.map_none, Option.or, lvSize]; omega
  | some n =>
    have := varintSize_pos1 n
    cases old <;> simp only [Option.or, Option.map, optBoolSize, lvSize] <;> omega

theorem optBytesSize_or (o old : Option (List w8)) :
    optBytesSize (o.or old) ≤ optBytesSize old + llSize o := by
  cases o with
  | none => simp only [Option.or, llSize]; omega
  | some bs => cases old <;> simp only [Option.or, optBytesSize, llSize] <;> omega

/-- **A scalar or `Context` record into a message's own fields**: its size grows by at most twice the
record's length. -/
theorem msgScal_size (f : MsgFC) (num : Nat) (v : Wire.FVal) :
    (msgScal f (num, v)).size ≤ f.size + 2 * ((Wire.tag num v.wt).length + v.payload.length) := by
  have e1 := optEnumSize_or (Wire.lastVarint [(num, v)] 1) f.type
  have e2 := optW64Size_or (Wire.lastVarint [(num, v)] 2) f.to
  have e3 := optW64Size_or (Wire.lastVarint [(num, v)] 3) f.frm
  have e4 := optW64Size_or (Wire.lastVarint [(num, v)] 4) f.term
  have e5 := optW64Size_or (Wire.lastVarint [(num, v)] 5) f.logTerm
  have e6 := optW64Size_or (Wire.lastVarint [(num, v)] 6) f.index
  have e8 := optW64Size_or (Wire.lastVarint [(num, v)] 8) f.commit
  have e13 := optW64Size_or (Wire.lastVarint [(num, v)] 13) f.vote
  have e10 := optBoolSize_or (Wire.lastVarint [(num, v)] 10) f.reject
  have e11 := optW64Size_or (Wire.lastVarint [(num, v)] 11) f.rejectHint
  have e12 := optBytesSize_or (Wire.lastLen [(num, v)] 12) f.context
  have hs := scal_sum_le num _ _ _ (asVal_size_le num v)
  rw [← lvSize_lastVarint_single, ← lvSize_lastVarint_single, ← lvSize_lastVarint_single,
    ← lvSize_lastVarint_single, ← lvSize_lastVarint_single, ← lvSize_lastVarint_single,
    ← lvSize_lastVarint_single, ← lvSize_lastVarint_single, ← lvSize_lastVarint_single,
    ← lvSize_lastVarint_single, ← llSize_lastLen_single] at hs
  simp only [MsgFC.size, msgScal]
  omega

/-! ## `SnapshotMetadata` and `Snapshot`, merging -/

/-- **One record into a metadata**: its size grows by at most twice the record's length. -/
theorem smApplyK_size {cd : Nat} {c c' : SnapMetaC} {p : Nat × Wire.FVal} (h : smApplyK cd c p = some c') :
    metaSize c' ≤ metaSize c + 2 * (Wire.record p.1 p.2).length := by
  obtain ⟨num, v⟩ := p
  have ht := tag_length_pos num v.wt
  have hrl : (Wire.record num v).length = (Wire.tag num v.wt).length + v.payload.length := by
    simp [Wire.record]
  rw [hrl]
  simp only [smApplyK] at h
  split at h
  · rename_i h1
    subst h1
    cases v with
    | len bs =>
      simp only at h
      split at h
      · cases h
      cases hcs : csDecodeInto (c.confState.getD csEmpty) bs with
      | none => simp [hcs] at h
      | some cs =>
        simp only [hcs, Option.map_some, Option.some.injEq] at h
        subst h
        have hsz := csDecodeInto_size hcs
        have htag : (Wire.tag 1 2).length = 1 := Wire.tag_length_small 1 2 (by decide)
        simp only [Wire.FVal.wt, htag, Wire.FVal.payload, List.length_append] at hsz ⊢
        simp only [metaSize]
        rcases hc : c.confState with _ | w
        · simp only [hc, Option.getD_none] at hsz ⊢
          have : csSize csEmpty = 0 := rfl
          have := lenSize_new (csSize cs) bs.length (by omega)
          simp only [varintSize] at this
          omega
        · simp only [hc, Option.getD_some] at hsz ⊢
          have := lenSize_grow (csSize w) (csSize cs) bs.length hsz
          simp only [varintSize] at this
          omega
    | varint n => simp only [Option.some.injEq] at h; subst h; omega
    | i64 n => simp only [Option.some.injEq] at h; subst h; omega
    | i32 n => simp only [Option.some.injEq] at h; subst h; omega
  · rename_i h1
    simp only [Option.some.injEq] at h
    subst h
    have hi := optW64Size_or (Wire.lastVarint [(num, v)] 2) c.index
    have htm := optW64Size_or (Wire.lastVarint [(num, v)] 3) c.term
    have hv := asVal_size_le num v
    rw [lvSize_lastVarint_single] at hi
    rw [lvSize_lastVarint_single] at htm
    simp only [metaSize]
    by_cases h2 : num = 2
    · subst h2; simp at hi htm; omega
    · by_cases h3 : num = 3
      · subst h3; simp at hi htm; omega
      · simp [h2, h3] at hi htm; omega

theorem foldlM_smApplyK_size (cd : Nat) : ∀ (ks : List (Nat × Wire.FVal)) (c c' : SnapMetaC),
    ks.foldlM (smApplyK cd) c = some c' → metaSize c' ≤ metaSize c + 2 * (Wire.encFields ks).length := by
  intro ks
  induction ks with
  | nil => intro c c' h; simp only [List.foldlM_nil] at h; cases h; simp
  | cons p ks ih =>
    intro c c' h
    rw [List.foldlM_cons] at h
    cases hc : smApplyK cd c p with
    | none => simp [hc] at h
    | some c1 =>
      simp only [hc] at h
      have h1 := ih c1 c' h
      have h2 := smApplyK_size hc
      simp only [Wire.encFields, List.length_append]
      omega

/-- **Decoding into a metadata**: its size grows by at most twice the input's length. -/
theorem smDecodeInto_size {cd : Nat} {c c' : SnapMetaC} {bs : List w8} (h : smDecodeInto cd c bs = some c') :
    metaSize c' ≤ metaSize c + 2 * bs.length := by
  unfold smDecodeInto at h
  cases hd : Wire.decode metaSchema bs with
  | none => simp [hd] at h
  | some pr =>
    obtain ⟨ks, uf⟩ := pr
    simp only [hd, Option.bind_some] at h
    cases hf : ks.foldlM (smApplyK cd) c with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := foldlM_smApplyK_size cd ks c c1 hf
      have h2 := decode_size hd
      have hu : c1.uf = c.uf := by
        have := foldlM_keep (smApplyK cd) (fun x : SnapMetaC => x.uf = c.uf)
          (fun a b a' hab ha => by rw [smApplyK_uf hab]; exact ha) ks c c1 hf rfl
        exact this
      simp only [metaSize, List.length_append] at h1 ⊢
      rw [hu] at h1
      omega

/-- **One record into a snapshot**: its size grows by at most twice the record's length. -/
theorem snapApplyK_size {cd : Nat} {c c' : SnapC} {p : Nat × Wire.FVal} (h : snapApplyK cd c p = some c') :
    snapSize c' ≤ snapSize c + 2 * (Wire.record p.1 p.2).length := by
  obtain ⟨num, v⟩ := p
  have ht := tag_length_pos num v.wt
  have hrl : (Wire.record num v).length = (Wire.tag num v.wt).length + v.payload.length := by
    simp [Wire.record]
  rw [hrl]
  simp only [snapApplyK] at h
  split at h
  · rename_i h1
    subst h1
    cases v with
    | len bs =>
      simp only at h
      split at h
      · cases h
      cases hm : smDecodeInto (cd - 1) (c.metadata.getD smEmpty) bs with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, Option.map_some, Option.some.injEq] at h
        subst h
        have hsz := smDecodeInto_size hm
        have htag : (Wire.tag 2 2).length = 1 := Wire.tag_length_small 2 2 (by decide)
        simp only [Wire.FVal.wt, htag, Wire.FVal.payload, List.length_append] at hsz ⊢
        simp only [snapSize]
        rcases hc : c.metadata with _ | w
        · simp only [hc, Option.getD_none] at hsz ⊢
          have : metaSize smEmpty = 0 := rfl
          have := lenSize_new (metaSize m) bs.length (by omega)
          simp only [varintSize] at this
          omega
        · simp only [hc, Option.getD_some] at hsz ⊢
          have := lenSize_grow (metaSize w) (metaSize m) bs.length hsz
          simp only [varintSize] at this
          omega
    | varint n => simp only [Option.some.injEq] at h; subst h; omega
    | i64 n => simp only [Option.some.injEq] at h; subst h; omega
    | i32 n => simp only [Option.some.injEq] at h; subst h; omega
  · simp only [Option.some.injEq] at h
    subst h
    have hd := optBytesSize_or (Wire.lastLen [(num, v)] 1) c.data
    have hv := asVal_size_le num v
    rw [llSize_lastLen_single] at hd
    simp only [snapSize]
    by_cases h1 : num = 1
    · subst h1; simp at hd; omega
    · simp [h1] at hd; omega

theorem foldlM_snapApplyK_size (cd : Nat) : ∀ (ks : List (Nat × Wire.FVal)) (c c' : SnapC),
    ks.foldlM (snapApplyK cd) c = some c' → snapSize c' ≤ snapSize c + 2 * (Wire.encFields ks).length := by
  intro ks
  induction ks with
  | nil => intro c c' h; simp only [List.foldlM_nil] at h; cases h; simp
  | cons p ks ih =>
    intro c c' h
    rw [List.foldlM_cons] at h
    cases hc : snapApplyK cd c p with
    | none => simp [hc] at h
    | some c1 =>
      simp only [hc] at h
      have h1 := ih c1 c' h
      have h2 := snapApplyK_size hc
      simp only [Wire.encFields, List.length_append]
      omega

/-- **Decoding into a snapshot**: its size grows by at most twice the input's length. -/
theorem snapDecodeInto_size {cd : Nat} {c c' : SnapC} {bs : List w8} (h : snapDecodeInto cd c bs = some c') :
    snapSize c' ≤ snapSize c + 2 * bs.length := by
  unfold snapDecodeInto at h
  cases hd : Wire.decode snapSchema bs with
  | none => simp [hd] at h
  | some pr =>
    obtain ⟨ks, uf⟩ := pr
    simp only [hd, Option.bind_some] at h
    cases hf : ks.foldlM (snapApplyK cd) c with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := foldlM_snapApplyK_size cd ks c c1 hf
      have h2 := decode_size hd
      have hu : c1.uf = c.uf :=
        foldlM_keep (snapApplyK cd) (fun x : SnapC => x.uf = c.uf)
          (fun a b a' hab ha => by rw [snapApplyK_uf hab]; exact ha) ks c c1 hf rfl
      simp only [snapSize, List.length_append] at h1 ⊢
      rw [hu] at h1
      omega

/-! ## `Message` -/

/-- **One record into a message**: its own fields' size and twice its responses' count grow by at most
twice the record's length (a response counted 2, whatever it holds). -/
theorem msgApplyKW_size {rd : List w8 → Option MsgT} {cd : Nat} {c c' : MsgT} {p : Nat × Wire.FVal}
    (h : msgApplyKW rd cd c p = some c') :
    c'.f.size + 2 * c'.resps.length ≤ c.f.size + 2 * c.resps.length + 2 * (Wire.record p.1 p.2).length := by
  obtain ⟨num, v⟩ := p
  have ht := tag_length_pos num v.wt
  have hrl : (Wire.record num v).length = (Wire.tag num v.wt).length + v.payload.length := by
    simp [Wire.record]
  rw [hrl]
  simp only [msgApplyKW] at h
  split at h
  · -- entries
    rename_i h7
    subst h7
    cases v with
    | len bs =>
      simp only at h
      split at h
      · cases h
      cases he : entDecodeC bs with
      | none => simp [he] at h
      | some e =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst h
        have hsz := entDecodeC_size he
        have htag : (Wire.tag 7 2).length = 1 := Wire.tag_length_small 7 2 (by decide)
        have := lenSize_new (entrySize e) bs.length hsz
        simp only [Wire.FVal.wt, htag, Wire.FVal.payload, List.length_append, MsgT.f_mk, MsgT.resps_mk]
        simp only [MsgFC.size, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        simp only [varintSize] at this
        omega
    | varint n => simp only [Option.some.injEq] at h; subst h; omega
    | i64 n => simp only [Option.some.injEq] at h; subst h; omega
    | i32 n => simp only [Option.some.injEq] at h; subst h; omega
  split at h
  · -- the snapshot, merged
    rename_i h7 h9
    subst h9
    cases v with
    | len bs =>
      simp only at h
      split at h
      · cases h
      cases hs : snapDecodeInto (cd - 1) (c.f.snapshot.getD snapEmpty) bs with
      | none => simp [hs] at h
      | some s =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        have hsz := snapDecodeInto_size hs
        have htag : (Wire.tag 9 2).length = 1 := Wire.tag_length_small 9 2 (by decide)
        simp only [Wire.FVal.wt, htag, Wire.FVal.payload, List.length_append, MsgT.f_mk, MsgT.resps_mk] at hsz ⊢
        simp only [MsgFC.size]
        rcases hc : c.f.snapshot with _ | w
        · simp only [hc, Option.getD_none] at hsz ⊢
          have : snapSize snapEmpty = 0 := rfl
          have := lenSize_new (snapSize s) bs.length (by omega)
          simp only [varintSize] at this
          omega
        · simp only [hc, Option.getD_some] at hsz ⊢
          have := lenSize_grow (snapSize w) (snapSize s) bs.length hsz
          simp only [varintSize] at this
          omega
    | varint n => simp only [Option.some.injEq] at h; subst h; omega
    | i64 n => simp only [Option.some.injEq] at h; subst h; omega
    | i32 n => simp only [Option.some.injEq] at h; subst h; omega
  split at h
  · -- a response
    rename_i h7 h9 h14
    subst h14
    cases v with
    | len bs =>
      simp only at h
      split at h
      · cases h
      cases hr : rd bs with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [MsgT.f_mk, MsgT.resps_mk, List.length_append, List.length_singleton, Wire.FVal.payload]
        have := varintSize_pos1 bs.length
        omega
    | varint n => simp only [Option.some.injEq] at h; subst h; omega
    | i64 n => simp only [Option.some.injEq] at h; subst h; omega
    | i32 n => simp only [Option.some.injEq] at h; subst h; omega
  · -- a scalar or `Context`
    simp only [Option.some.injEq] at h
    subst h
    have := msgScal_size c.f num v
    simp only [MsgT.f_mk, MsgT.resps_mk]
    omega

theorem foldlM_msgApplyKW_size (rd : List w8 → Option MsgT) (cd : Nat) :
    ∀ (ks : List (Nat × Wire.FVal)) (c c' : MsgT), ks.foldlM (msgApplyKW rd cd) c = some c' →
    c'.f.size + 2 * c'.resps.length ≤ c.f.size + 2 * c.resps.length + 2 * (Wire.encFields ks).length := by
  intro ks
  induction ks with
  | nil => intro c c' h; simp only [List.foldlM_nil] at h; cases h; simp
  | cons p ks ih =>
    intro c c' h
    rw [List.foldlM_cons] at h
    cases hc : msgApplyKW rd cd c p with
    | none => simp [hc] at h
    | some c1 =>
      simp only [hc] at h
      have h1 := ih c1 c' h
      have h2 := msgApplyKW_size hc
      simp only [Wire.encFields, List.length_append]
      omega

/-- **Decoding into a message**: its own fields' size and twice its responses' count grow by at most twice
the input's length. -/
theorem msgDecodeInto_size {cd : Nat} {c c' : MsgT} {bs : List w8} (h : msgDecodeInto cd c bs = some c') :
    c'.f.size + 2 * c'.resps.length ≤ c.f.size + 2 * c.resps.length + 2 * bs.length := by
  rw [msgDecodeInto_eq] at h
  unfold msgDecodeWith at h
  cases hd : Wire.decode msgSchema bs with
  | none => simp [hd] at h
  | some pr =>
    obtain ⟨ks, uf⟩ := pr
    simp only [hd, Option.bind_some] at h
    cases hf : ks.foldlM (msgApplyKW (msgRec cd) cd) c with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := foldlM_msgApplyKW_size (msgRec cd) cd ks c c1 hf
      have h2 := decode_size hd
      have hu : c1.f.uf = c.f.uf :=
        foldlM_keep (msgApplyKW (msgRec cd) cd) (fun x : MsgT => x.f.uf = c.f.uf)
          (fun a b a' hab ha => by rw [msgApplyKW_uf hab]; exact ha) ks c c1 hf rfl
      simp only [MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
      simp only [MsgFC.size, List.length_append] at h1 ⊢
      rw [hu] at h1
      omega

/-- **`proto.Unmarshal`'s message is at most twice its bytes**, its responses counted 2 each. -/
theorem msgDecodeC_size {bs : List w8} {t : MsgT} (h : msgDecodeC bs = some t) :
    t.f.size + 2 * t.resps.length ≤ 2 * bs.length := by
  have := msgDecodeInto_size h
  have h0 : msgEmpty.f.size = 0 := rfl
  have h1 : msgEmpty.resps.length = 0 := rfl
  omega

theorem respsSize_blank (rs : List (Loc × MsgC)) : respsSize (rs.map fun r => (r.1, MsgC.blank)) = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, respsSize, ih, List.length_cons]
    have hb : msgSize MsgC.blank = 0 := by
      simp [MsgC.blank, msgSize, respsSize, MsgFC.size, optVarintSize, optW64Size, optBoolSize, optBytesSize]
    have h0 : varintSize 0 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
    simp only [hb, lenSize, h0]
    omega

/-- **The registered decoded content's size**: the own fields', and 2 per (blank) response. -/
theorem msgSize_blankResps (f : MsgFC) (rs : List (Loc × MsgC)) :
    msgSize (.mk f (rs.map fun r => (r.1, MsgC.blank))) = f.size + 2 * rs.length := by
  simp only [msgSize, respsSize_blank]

end pure

end EtcdGrove
end Perennial

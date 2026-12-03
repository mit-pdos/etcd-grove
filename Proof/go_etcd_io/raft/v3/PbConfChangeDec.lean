/-
**Decoding into a `raftpb.ConfChange` and a `raftpb.ConfChangeSingle`, as the generated
`PbModelDecode`/`PbModelUnmarshal` do** (#37 stage S3d): the vocabulary of their specs, as
`raftpb.Entry`'s (`PbEntryDec.lean`).

- `cc1DecodeInto c bs` (`ccs…` for a `ConfChangeSingle`): `Wire.lean`'s decoder (`Wire.decode
  ccSchema`) merged into a message holding `c` (each known record in input order, a scalar's last one
  winning, an enum the low 32 bits of its varint, `Context` a copy of the last one's bytes, never nil;
  the unknown fields appended as the decoder leaves them); `cc1DecodeC bs` from the empty message
  (`proto.Unmarshal`), whose getters are `PbWireRaft.lean`'s `cc1DecodeRaw bs` (`cc1DecodeRaw_eq`;
  `ccsDecodeRaw_eq`).
- `cc1DecStep c num wt bs`: one record's value (`PbModelDecodeField`), after its tag;
  `cc1DecodeInto_step` is the decoder's loop body over it.
- `cc1DecSt l c`: a `*raftpb.ConfChange` at `l` holding `c` while it is decoded, owned whole; what
  `PbModelUnmarshal` leaves (neither type has a registered instance).
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 PbDec

/-! ## `ConfChange`: the pure decoder -/

/-- **A `ConfChange`'s wire content**: each proto2 optional field's presence, the unknown fields. -/
structure CC1C [GooseExts] where
  id : Option w64
  type : Option w32
  nodeId : Option w64
  context : Option (List w8)
  uf : List w8

section pure
variable [GooseExts]

/-- A known record's value written into the conf change (`PbModelDecodeField`'s known cases). -/
def cc1ApplyK (c : CC1C) (pr : Nat × Wire.FVal) : CC1C :=
  { c with
    id := ((Wire.lastVarint [pr] 1).map (BitVec.ofNat 64)).or c.id
    type := ((Wire.lastVarint [pr] 2).map (BitVec.ofNat 32)).or c.type
    nodeId := ((Wire.lastVarint [pr] 3).map (BitVec.ofNat 64)).or c.nodeId
    context := (Wire.lastLen [pr] 4).or c.context }

/-- **Decoded records and unknown fields merged into `c`**. -/
def cc1Merge (c : CC1C) (pr : List (Nat × Wire.FVal) × List w8) : CC1C :=
  { pr.1.foldl cc1ApplyK c with uf := c.uf ++ pr.2 }

/-- **`bs` decoded into a `ConfChange` holding `c`**, or `none` where it errs. -/
def cc1DecodeInto (c : CC1C) (bs : List w8) : Option CC1C :=
  (Wire.decode ccSchema bs).map (cc1Merge c)

/-- The empty `ConfChange` (`ConfChange{}`). -/
def cc1Empty : CC1C := ⟨none, none, none, none, []⟩

/-- **`proto.Unmarshal` into a `ConfChange`**: what it then holds exactly, or `none` where it returns an error. -/
def cc1DecodeC (bs : List w8) : Option CC1C := cc1DecodeInto cc1Empty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def cc1DecStep (c : CC1C) (num wt : Nat) (bs : List w8) : Option (CC1C × List w8) :=
  if Wire.known ccSchema num wt then
    (Wire.readKnown wt bs).map fun q => (cc1ApplyK c (num, q.1), q.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem foldl_cc1ApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : CC1C) (u : List w8),
    ks.foldl cc1ApplyK { c with uf := u } = { ks.foldl cc1ApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons q ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : cc1ApplyK { c with uf := u } q = { cc1ApplyK c q with uf := u } := rfl
    rw [this, ih]

theorem cc1DecodeInto_nil (c : CC1C) : cc1DecodeInto c [] = some c := by
  simp [cc1DecodeInto, Wire.decode_nil, cc1Merge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem cc1DecodeInto_step (c : CC1C) (bs : List w8) (hne : bs ≠ []) :
    cc1DecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match cc1DecStep c num wt r with
          | none => none
          | some (c', r') => cc1DecodeInto c' r' := by
  unfold cc1DecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold cc1DecStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext q
        simp only [Function.comp, cc1Merge, foldl_cc1ApplyK_uf, List.append_assoc]

theorem foldl_cc1ApplyK (ks : List (Nat × Wire.FVal)) : ∀ (c : CC1C),
    (ks.foldl cc1ApplyK c).id = ((Wire.lastVarint ks 1).map (BitVec.ofNat 64)).or c.id ∧
    (ks.foldl cc1ApplyK c).type = ((Wire.lastVarint ks 2).map (BitVec.ofNat 32)).or c.type ∧
    (ks.foldl cc1ApplyK c).nodeId = ((Wire.lastVarint ks 3).map (BitVec.ofNat 64)).or c.nodeId ∧
    (ks.foldl cc1ApplyK c).context = (Wire.lastLen ks 4).or c.context := by
  induction ks with
  | nil => intro c; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons q ks ih =>
    intro c
    obtain ⟨h1, h2, h3, h4⟩ := ih (cc1ApplyK c q)
    rw [List.foldl_cons, h1, h2, h3, h4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lastVarint_cons q ks 1, map_or_or]; rfl
    · rw [lastVarint_cons q ks 2, map_or_or]; rfl
    · rw [lastVarint_cons q ks 3, map_or_or]; rfl
    · rw [lastLen_cons q ks 4, or_or]; rfl

/-- **`proto.Unmarshal`'s `ConfChange`, read through the getters, is `cc1DecodeRaw`'s** (`PbWireRaft.lean`). -/
theorem cc1DecodeRaw_eq (bs : List w8) :
    cc1DecodeRaw bs = (cc1DecodeC bs).map fun c => (c.id.getD 0, c.type.getD 0, c.nodeId.getD 0, c.context.getD []) := by
  unfold cc1DecodeRaw cc1DecodeC cc1DecodeInto
  cases hd : Wire.decode ccSchema bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨h1, h2, h3, h4⟩ := foldl_cc1ApplyK q.1 cc1Empty
    simp only [cc1Merge]
    rw [h1, h2, h3, h4]
    have e1 : (cc1Empty : CC1C).id = none := rfl
    have e2 : (cc1Empty : CC1C).type = none := rfl
    have e3 : (cc1Empty : CC1C).nodeId = none := rfl
    have e4 : (cc1Empty : CC1C).context = none := rfl
    rw [e1, e2, e3, e4]
    congr 1
    · cases Wire.lastVarint q.1 1 <;> rfl
    · congr 1
      · cases Wire.lastVarint q.1 2 <;> rfl
      · congr 1
        · cases Wire.lastVarint q.1 3 <;> rfl
        · cases Wire.lastLen q.1 4 <;> rfl

/-- The decoded `ConfChange`'s unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem cc1DecodeC_uf {bs : List w8} {c : CC1C} (h : cc1DecodeC bs = some c) :
    ufWire ccSchema c.uf := by
  unfold cc1DecodeC cc1DecodeInto at h
  cases hd : Wire.decode ccSchema bs with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [cc1Merge, cc1Empty] using Wire.decode_ufWire (ks := q.1) (uf := q.2) (by rw [hd])

theorem known_cc1 (num wt : Nat) :
    Wire.known ccSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) ∨ (num = 4 ∧ wt = 2) := by
  simp only [Wire.known, ccSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem cc1DecStep_id (c : CC1C) (bs : List w8) :
    cc1DecStep c 1 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with id := some (BitVec.ofNat 64 q.1) }, q.2) := by
  unfold cc1DecStep
  simp only [show Wire.known ccSchema 1 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [cc1ApplyK, Wire.lastVarint, Wire.lastLen]

theorem cc1DecStep_type (c : CC1C) (bs : List w8) :
    cc1DecStep c 2 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with type := some (BitVec.ofNat 32 q.1) }, q.2) := by
  unfold cc1DecStep
  simp only [show Wire.known ccSchema 2 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [cc1ApplyK, Wire.lastVarint, Wire.lastLen]

theorem cc1DecStep_nodeId (c : CC1C) (bs : List w8) :
    cc1DecStep c 3 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with nodeId := some (BitVec.ofNat 64 q.1) }, q.2) := by
  unfold cc1DecStep
  simp only [show Wire.known ccSchema 3 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [cc1ApplyK, Wire.lastVarint, Wire.lastLen]

theorem cc1DecStep_context (c : CC1C) (bs : List w8) :
    cc1DecStep c 4 2 bs = (Wire.readLen bs).map fun q => ({ c with context := some q.1 }, q.2) := by
  unfold cc1DecStep
  simp only [show Wire.known ccSchema 4 2 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> simp [cc1ApplyK, Wire.lastVarint, Wire.lastLen]

theorem cc1DecStep_unknown (c : CC1C) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) ∨ (num = 4 ∧ wt = 2))) :
    cc1DecStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold cc1DecStep
  have : Wire.known ccSchema num wt = false := by
    cases hk : Wire.known ccSchema num wt
    · rfl
    · exact absurd ((known_cc1 num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `cc1DecStep` leaves is a suffix of its input. -/
theorem cc1DecStep_drop {c c' : CC1C} {num wt : Nat} {bs r : List w8}
    (h : cc1DecStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold cc1DecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop (v := q.1) (by rw [hk]),
        Nat.le_of_lt (Wire.readKnown_suffix (v := q.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

end pure


/-! ## `ConfChangeSingle`: the pure decoder -/

/-- **A `ConfChangeSingle`'s wire content**: each proto2 optional field's presence, the unknown fields. -/
structure CCSC [GooseExts] where
  type : Option w32
  nodeId : Option w64
  uf : List w8

section pure
variable [GooseExts]

/-- A known record's value written into the change (`PbModelDecodeField`'s known cases). -/
def ccsApplyK (c : CCSC) (pr : Nat × Wire.FVal) : CCSC :=
  { c with
    type := ((Wire.lastVarint [pr] 1).map (BitVec.ofNat 32)).or c.type
    nodeId := ((Wire.lastVarint [pr] 2).map (BitVec.ofNat 64)).or c.nodeId }

/-- **Decoded records and unknown fields merged into `c`**. -/
def ccsMerge (c : CCSC) (pr : List (Nat × Wire.FVal) × List w8) : CCSC :=
  { pr.1.foldl ccsApplyK c with uf := c.uf ++ pr.2 }

/-- **`bs` decoded into a `ConfChangeSingle` holding `c`**, or `none` where it errs. -/
def ccsDecodeInto (c : CCSC) (bs : List w8) : Option CCSC :=
  (Wire.decode ccsSchema bs).map (ccsMerge c)

/-- The empty `ConfChangeSingle` (`ConfChangeSingle{}`). -/
def ccsEmpty : CCSC := ⟨none, none, []⟩

/-- **`proto.Unmarshal` into a `ConfChangeSingle`**: what it then holds exactly, or `none` where it returns an error. -/
def ccsDecodeC (bs : List w8) : Option CCSC := ccsDecodeInto ccsEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def ccsDecStep (c : CCSC) (num wt : Nat) (bs : List w8) : Option (CCSC × List w8) :=
  if Wire.known ccsSchema num wt then
    (Wire.readKnown wt bs).map fun q => (ccsApplyK c (num, q.1), q.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem foldl_ccsApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : CCSC) (u : List w8),
    ks.foldl ccsApplyK { c with uf := u } = { ks.foldl ccsApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons q ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : ccsApplyK { c with uf := u } q = { ccsApplyK c q with uf := u } := rfl
    rw [this, ih]

theorem ccsDecodeInto_nil (c : CCSC) : ccsDecodeInto c [] = some c := by
  simp [ccsDecodeInto, Wire.decode_nil, ccsMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem ccsDecodeInto_step (c : CCSC) (bs : List w8) (hne : bs ≠ []) :
    ccsDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match ccsDecStep c num wt r with
          | none => none
          | some (c', r') => ccsDecodeInto c' r' := by
  unfold ccsDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold ccsDecStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext q
        simp only [Function.comp, ccsMerge, foldl_ccsApplyK_uf, List.append_assoc]

theorem foldl_ccsApplyK (ks : List (Nat × Wire.FVal)) : ∀ (c : CCSC),
    (ks.foldl ccsApplyK c).type = ((Wire.lastVarint ks 1).map (BitVec.ofNat 32)).or c.type ∧
    (ks.foldl ccsApplyK c).nodeId = ((Wire.lastVarint ks 2).map (BitVec.ofNat 64)).or c.nodeId := by
  induction ks with
  | nil => intro c; exact ⟨rfl, rfl⟩
  | cons q ks ih =>
    intro c
    obtain ⟨h1, h2⟩ := ih (ccsApplyK c q)
    rw [List.foldl_cons, h1, h2]
    refine ⟨?_, ?_⟩
    · rw [lastVarint_cons q ks 1, map_or_or]; rfl
    · rw [lastVarint_cons q ks 2, map_or_or]; rfl

/-- **`proto.Unmarshal`'s `ConfChangeSingle`, read through the getters, is `ccsDecodeRaw`'s** (`PbWireRaft.lean`). -/
theorem ccsDecodeRaw_eq (bs : List w8) :
    ccsDecodeRaw bs = (ccsDecodeC bs).map fun c => (c.type.getD 0, c.nodeId.getD 0) := by
  unfold ccsDecodeRaw ccsDecodeC ccsDecodeInto
  cases hd : Wire.decode ccsSchema bs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨h1, h2⟩ := foldl_ccsApplyK q.1 ccsEmpty
    simp only [ccsMerge]
    rw [h1, h2]
    have e1 : (ccsEmpty : CCSC).type = none := rfl
    have e2 : (ccsEmpty : CCSC).nodeId = none := rfl
    rw [e1, e2]
    congr 1
    · cases Wire.lastVarint q.1 1 <;> rfl
    · cases Wire.lastVarint q.1 2 <;> rfl

/-- The decoded `ConfChangeSingle`'s unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem ccsDecodeC_uf {bs : List w8} {c : CCSC} (h : ccsDecodeC bs = some c) :
    ufWire ccsSchema c.uf := by
  unfold ccsDecodeC ccsDecodeInto at h
  cases hd : Wire.decode ccsSchema bs with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [ccsMerge, ccsEmpty] using Wire.decode_ufWire (ks := q.1) (uf := q.2) (by rw [hd])

theorem known_ccs (num wt : Nat) :
    Wire.known ccsSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) := by
  simp only [Wire.known, ccsSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem ccsDecStep_type (c : CCSC) (bs : List w8) :
    ccsDecStep c 1 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with type := some (BitVec.ofNat 32 q.1) }, q.2) := by
  unfold ccsDecStep
  simp only [show Wire.known ccsSchema 1 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [ccsApplyK, Wire.lastVarint]

theorem ccsDecStep_nodeId (c : CCSC) (bs : List w8) :
    ccsDecStep c 2 0 bs =
      (Wire.readVarint bs).map fun q => ({ c with nodeId := some (BitVec.ofNat 64 q.1) }, q.2) := by
  unfold ccsDecStep
  simp only [show Wire.known ccsSchema 2 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [ccsApplyK, Wire.lastVarint]

theorem ccsDecStep_unknown (c : CCSC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0))) :
    ccsDecStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold ccsDecStep
  have : Wire.known ccsSchema num wt = false := by
    cases hk : Wire.known ccsSchema num wt
    · rfl
    · exact absurd ((known_ccs num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `ccsDecStep` leaves is a suffix of its input. -/
theorem ccsDecStep_drop {c c' : CCSC} {num wt : Nat} {bs r : List w8}
    (h : ccsDecStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold ccsDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some q =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop (v := q.1) (by rw [hk]),
        Nat.le_of_lt (Wire.readKnown_suffix (v := q.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

end pure


section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*raftpb.ConfChange` at `l` holding `c` while it is decoded**, owned whole (its cells owned,
the unknown fields with their capacity); also what `PbModelUnmarshal` leaves. -/
def cc1DecSt (l : Loc) (c : CC1C) : IProp GF :=
  iprop(∃ v : raftpb.ConfChange,
    l ↦ v ∗ PbDec.cellOwn v.Id' c.id ∗ PbDec.cellOwn v.Type' c.type ∗ PbDec.cellOwn v.NodeId' c.nodeId ∗ PbDec.bytesOwn v.Context' c.context ∗ v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty `ConfChange`, from a zero struct. -/
theorem cc1DecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.ConfChange) : IProp GF) ⊢ cc1DecSt l cc1Empty := by
  iintro Hl
  unfold cc1DecSt
  iexists _
  iframe Hl
  simp only [cc1Empty, PbDec.cellOwn, PbDec.bytesOwn]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

/-- **A `*raftpb.ConfChangeSingle` at `l` holding `c` while it is decoded**, owned whole (its cells owned,
the unknown fields with their capacity); also what `PbModelUnmarshal` leaves. -/
def ccsDecSt (l : Loc) (c : CCSC) : IProp GF :=
  iprop(∃ v : raftpb.ConfChangeSingle,
    l ↦ v ∗ PbDec.cellOwn v.Type' c.type ∗ PbDec.cellOwn v.NodeId' c.nodeId ∗ v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty `ConfChangeSingle`, from a zero struct. -/
theorem ccsDecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.ConfChangeSingle) : IProp GF) ⊢ ccsDecSt l ccsEmpty := by
  iintro Hl
  unfold ccsDecSt
  iexists _
  iframe Hl
  simp only [ccsEmpty, PbDec.cellOwn]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

end defs

end EtcdGrove
end Perennial

/-
**Decoding into a `raftpb.HardState`, as the generated `PbModelDecode`/`PbModelUnmarshal` do** (#37
stage S3d): the vocabulary of their specs, as `raftpb.Entry`'s (`Proof/go_etcd_io/raft/v3/PbEntryDec.lean`)
and `walpb.Record`'s.

- `hsDecodeInto c bs`: `Wire.lean`'s decoder (`Wire.decode hsSchema`) merged into a hard state holding
  `c` (`hsMerge`: each known record in input order, a scalar's last one winning; the unknown fields
  appended as the decoder leaves them); `hsDecodeC bs` from the empty hard state (`proto.Unmarshal`).
  (Unlike `Entry`'s, the registered instance's decoder `hsDecode` is still opaque, its round trip the
  axiom `hsEncC_ok`: `hsDecodeC` is not yet related to it.)
- `hsDecStep c num wt bs`: one record's value (`PbModelDecodeField`), after its tag;
  `hsDecodeInto_step` is the decoder's loop body over it.
- `hsDecSt l c`: a `*raftpb.HardState` at `l` holding `c` while it is decoded, owned whole (its scalar
  cells owned, the unknown fields with their capacity); `hsDecSt_freeze` makes it the decoded object of
  the registered instance (`pbHsC`'s `decC`, `hsDecC`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardState
public import Proof.go_etcd_io.raft.v3.PbEntryDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 PbDec

/-! ## The pure decoder, merging into a hard state -/

section pure
variable [GooseExts]

/-- A known record's value written into the hard state (`PbModelDecodeField`'s three known cases: a
varint numbered 1 (`Term`), 2 (`Vote`) or 3 (`Commit`)). -/
def hsApplyK (c : WalHsC) (p : Nat × Wire.FVal) : WalHsC :=
  { c with
    term := ((Wire.lastVarint [p] 1).map (BitVec.ofNat 64)).or c.term
    vote := ((Wire.lastVarint [p] 2).map (BitVec.ofNat 64)).or c.vote
    commit := ((Wire.lastVarint [p] 3).map (BitVec.ofNat 64)).or c.commit }

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def hsMerge (c : WalHsC) (p : List (Nat × Wire.FVal) × List w8) : WalHsC :=
  { p.1.foldl hsApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a hard state holding `c`** (protobuf-go's `unmarshalPointer`, merging), or
`none` where it errs. -/
def hsDecodeInto (c : WalHsC) (bs : List w8) : Option WalHsC :=
  (Wire.decode hsSchema bs).map (hsMerge c)

/-- The empty entry (`HardState{}`). -/
def hsEmpty : WalHsC := ⟨none, none, none, []⟩

/-- **`proto.Unmarshal` into a `raftpb.HardState`**: what the hard state then holds exactly, or `none` where
it returns an error. -/
def hsDecodeC (bs : List w8) : Option WalHsC := hsDecodeInto hsEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`): a
known one written into the hard state, any other one skipped and kept in the unknown fields (its tag
re-encoded); the hard state after it and the input after the value. -/
def hsDecStep (c : WalHsC) (num wt : Nat) (bs : List w8) : Option (WalHsC × List w8) :=
  if Wire.known hsSchema num wt then
    (Wire.readKnown wt bs).map fun p => (hsApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem foldl_hsApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : WalHsC) (u : List w8),
    ks.foldl hsApplyK { c with uf := u } = { ks.foldl hsApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : hsApplyK { c with uf := u } p = { hsApplyK c p with uf := u } := rfl
    rw [this, ih]

theorem hsDecodeInto_nil (c : WalHsC) : hsDecodeInto c [] = some c := by
  simp [hsDecodeInto, Wire.decode_nil, hsMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem hsDecodeInto_step (c : WalHsC) (bs : List w8) (hne : bs ≠ []) :
    hsDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match hsDecStep c num wt r with
          | none => none
          | some (c', r') => hsDecodeInto c' r' := by
  unfold hsDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold hsDecStep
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
        funext p
        simp only [Function.comp, hsMerge, foldl_hsApplyK_uf, List.append_assoc]

/-- The decoded hard state's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem hsDecodeC_uf {bs : List w8} {c : WalHsC} (h : hsDecodeC bs = some c) :
    ufWire hsSchema c.uf := by
  unfold hsDecodeC hsDecodeInto at h
  cases hd : Wire.decode hsSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [hsMerge, hsEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

theorem known_hs (num wt : Nat) :
    Wire.known hsSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) := by
  simp only [Wire.known, hsSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `hsDecStep` field by field (`PbModelDecodeField`'s cases) -/

theorem hsDecStep_term (c : WalHsC) (bs : List w8) :
    hsDecStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with term := some (BitVec.ofNat 64 p.1) }, p.2) := by
  unfold hsDecStep
  simp only [show Wire.known hsSchema 1 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [hsApplyK, Wire.lastVarint]

theorem hsDecStep_vote (c : WalHsC) (bs : List w8) :
    hsDecStep c 2 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with vote := some (BitVec.ofNat 64 p.1) }, p.2) := by
  unfold hsDecStep
  simp only [show Wire.known hsSchema 2 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [hsApplyK, Wire.lastVarint]

theorem hsDecStep_commit (c : WalHsC) (bs : List w8) :
    hsDecStep c 3 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with commit := some (BitVec.ofNat 64 p.1) }, p.2) := by
  unfold hsDecStep
  simp only [show Wire.known hsSchema 3 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [hsApplyK, Wire.lastVarint]

theorem hsDecStep_unknown (c : WalHsC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0))) :
    hsDecStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold hsDecStep
  have : Wire.known hsSchema num wt = false := by
    cases hk : Wire.known hsSchema num wt
    · rfl
    · exact absurd ((known_hs num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `hsDecStep` leaves is a suffix of its input. -/
theorem hsDecStep_drop {c c' : WalHsC} {num wt : Nat} {bs r : List w8}
    (h : hsDecStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold hsDecStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop (v := p.1) (by rw [hk]),
        Nat.le_of_lt (Wire.readKnown_suffix (v := p.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

end pure

/-! ## The hard state while it is decoded -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*raftpb.HardState` at `l` holding `c` while it is decoded**, owned whole. -/
def hsDecSt (l : Loc) (c : WalHsC) : IProp GF :=
  iprop(∃ v : raftpb.HardState,
    l ↦ v ∗ PbDec.cellOwn v.Term' c.term ∗ PbDec.cellOwn v.Vote' c.vote ∗
    PbDec.cellOwn v.Commit' c.commit ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty hard state, from a zero struct. -/
theorem hsDecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.HardState) : IProp GF) ⊢ hsDecSt l hsEmpty := by
  iintro Hl
  unfold hsDecSt
  iexists _
  iframe Hl
  simp only [hsEmpty, PbDec.cellOwn]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

/-- **The decoded hard state, frozen into the decoded object** (`pbHsC`'s `decC`, `hsDecC`): its
cells made persistent, its hidden fields owned. -/
theorem hsDecSt_freeze (l : Loc) (c : WalHsC) (hu : ufWire hsSchema c.uf) :
    hsDecSt (GF := GF) l c ⊢ |==> hsDecC l c := by
  unfold hsDecSt hsDecC hsOwnC
  iintro ⟨%v, Hl, Ht, Hv, Hc, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HT, HV, HC, HU, HSC, -⟩
  imod PbDec.cellOwn_freeze _ _ $$ Ht with #Ht
  imod PbDec.cellOwn_freeze _ _ $$ Hv with #Hv
  imod PbDec.cellOwn_freeze _ _ $$ Hc with #Hc
  imodintro
  isplitl
  · iexists v.Term', v.Vote', v.Commit', v.state', v.sizeCache', v.unknownFields'
    isplitr
    · ipureintro; exact Hnn
    iframe
    iframe Ht Hv Hc
  · ipureintro; exact hu

end defs

end EtcdGrove
end Perennial

/-
**Decoding into a `raftpb.Entry`, as the generated `PbModelDecode`/`PbModelUnmarshal` do** (#37
stage S3d): the vocabulary of their specs, as `walpb.Record`'s (`PbRecordDec.lean`, stage S3c).

- `entDecodeInto c bs`: `Wire.lean`'s decoder (`Wire.decode entrySchema`) merged into an entry holding
  `c` (`entMerge`: each known record in input order, a scalar's last one winning, `Type` the low 32
  bits of its varint, `Data` a copy of the last one's bytes, never nil; the unknown fields appended as
  the decoder leaves them); `entDecodeC bs` from the empty entry (`proto.Unmarshal`), whose getters are
  `PbWireRaft.lean`'s `entDecodeRaw bs` (`entDecodeRaw_eq`), whose model is `entDecode bs`
  (`entDecode_eq`).
- `entDecStep c num wt bs`: one record's value (`PbModelDecodeField`), after its tag;
  `entDecodeInto_step` is the decoder's loop body over it.
- `entDecSt l c`: a `*raftpb.Entry` at `l` holding `c` while it is decoded, owned whole (its scalar
  cells owned, so that they can be written; the unknown fields with their capacity, so that they can
  be appended to); `entDecSt_freeze` makes it the decoded object of the registered instance
  (`pbEntryC`'s `decC`, `entPtsCC l (DFrac.own 1)`: the hidden fields put into the `protobuf`
  invariant, `pbMsg`).
- `PbDec.cellOwn`, `PbDec.bytesOwn`: a proto2 optional scalar's cell and a `bytes` field, owned (also
  `raftpb.HardState`'s, `RaftModel/PbHardStateDec.lean`).
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryTypeCore
public import Proof.google_golang_org.protobuf.proto.WireRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

/-! ## Generic facts of the decoders' merges -/

namespace PbDec

theorem getLast?_append_or {α : Type} (a b : List α) :
    (a ++ b).getLast? = b.getLast?.or a.getLast? := by
  rw [List.getLast?_append]

theorem lastVarint_cons (p : Nat × Wire.FVal) (ks : List (Nat × Wire.FVal)) (n : Nat) :
    Wire.lastVarint (p :: ks) n = (Wire.lastVarint ks n).or (Wire.lastVarint [p] n) := by
  unfold Wire.lastVarint
  rw [show p :: ks = [p] ++ ks from rfl, List.filterMap_append, getLast?_append_or]

theorem lastLen_cons (p : Nat × Wire.FVal) (ks : List (Nat × Wire.FVal)) (n : Nat) :
    Wire.lastLen (p :: ks) n = (Wire.lastLen ks n).or (Wire.lastLen [p] n) := by
  unfold Wire.lastLen
  rw [show p :: ks = [p] ++ ks from rfl, List.filterMap_append, getLast?_append_or]

theorem map_or_or {α β : Type} (g : α → β) (a b : Option α) (c : Option β) :
    ((a.or b).map g).or c = (a.map g).or ((b.map g).or c) := by
  cases a <;> cases b <;> rfl

theorem or_or {α : Type} (a b c : Option α) : (a.or b).or c = a.or (b.or c) := by
  cases a <;> cases b <;> rfl

end PbDec

open PbDec

/-! ## The pure decoder, merging into an entry -/

section pure
variable [GooseExts]

/-- A known record's value written into the entry (`PbModelDecodeField`'s four known cases: a varint
numbered 1 (`Type`, its low 32 bits), 2 (`Term`) or 3 (`Index`), a length-delimited value numbered 4
(`Data`); read off the one record as `entDecodeRaw` reads the last one). -/
def entApplyK (c : EntryC) (p : Nat × Wire.FVal) : EntryC :=
  { c with
    type := ((Wire.lastVarint [p] 1).map (BitVec.ofNat 32)).or c.type
    term := ((Wire.lastVarint [p] 2).map (BitVec.ofNat 64)).or c.term
    index := ((Wire.lastVarint [p] 3).map (BitVec.ofNat 64)).or c.index
    data := (Wire.lastLen [p] 4).or c.data }

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def entMerge (c : EntryC) (p : List (Nat × Wire.FVal) × List w8) : EntryC :=
  { p.1.foldl entApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into an entry holding `c`** (protobuf-go's `unmarshalPointer`, merging), or
`none` where it errs. -/
def entDecodeInto (c : EntryC) (bs : List w8) : Option EntryC :=
  (Wire.decode entrySchema bs).map (entMerge c)

/-- The empty entry (`Entry{}`). -/
def entEmpty : EntryC := ⟨none, none, none, none, []⟩

/-- **`proto.Unmarshal` into a `raftpb.Entry`**: what the entry then holds exactly, or `none` where
it returns an error. -/
def entDecodeC (bs : List w8) : Option EntryC := entDecodeInto entEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`): a
known one written into the entry, any other one skipped and kept in the unknown fields (its tag
re-encoded); the entry after it and the input after the value. -/
def entDecStep (c : EntryC) (num wt : Nat) (bs : List w8) : Option (EntryC × List w8) :=
  if Wire.known entrySchema num wt then
    (Wire.readKnown wt bs).map fun p => (entApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem foldl_entApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : EntryC) (u : List w8),
    ks.foldl entApplyK { c with uf := u } = { ks.foldl entApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : entApplyK { c with uf := u } p = { entApplyK c p with uf := u } := rfl
    rw [this, ih]

theorem entDecodeInto_nil (c : EntryC) : entDecodeInto c [] = some c := by
  simp [entDecodeInto, Wire.decode_nil, entMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem entDecodeInto_step (c : EntryC) (bs : List w8) (hne : bs ≠ []) :
    entDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match entDecStep c num wt r with
          | none => none
          | some (c', r') => entDecodeInto c' r' := by
  unfold entDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold entDecStep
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
        simp only [Function.comp, entMerge, foldl_entApplyK_uf, List.append_assoc]

/-- A scalar's last varint record (if any), else what it was; `Data`'s last record. -/
theorem foldl_entApplyK (ks : List (Nat × Wire.FVal)) : ∀ (c : EntryC),
    (ks.foldl entApplyK c).type = ((Wire.lastVarint ks 1).map (BitVec.ofNat 32)).or c.type ∧
    (ks.foldl entApplyK c).term = ((Wire.lastVarint ks 2).map (BitVec.ofNat 64)).or c.term ∧
    (ks.foldl entApplyK c).index = ((Wire.lastVarint ks 3).map (BitVec.ofNat 64)).or c.index ∧
    (ks.foldl entApplyK c).data = (Wire.lastLen ks 4).or c.data := by
  induction ks with
  | nil => intro c; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p ks ih =>
    intro c
    obtain ⟨h1, h2, h3, h4⟩ := ih (entApplyK c p)
    rw [List.foldl_cons, h1, h2, h3, h4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lastVarint_cons p ks 1, map_or_or]; rfl
    · rw [lastVarint_cons p ks 2, map_or_or]; rfl
    · rw [lastVarint_cons p ks 3, map_or_or]; rfl
    · rw [lastLen_cons p ks 4, or_or]; rfl

/-- **`proto.Unmarshal`'s entry, read through the getters, is `entDecodeRaw`'s**
(`PbWireRaft.lean`). -/
theorem entDecodeRaw_eq (bs : List w8) :
    entDecodeRaw bs = (entDecodeC bs).map fun c =>
      (c.term.getD 0, c.index.getD 0, c.type.getD 0, c.data.getD []) := by
  unfold entDecodeRaw entDecodeC entDecodeInto
  cases hd : Wire.decode entrySchema bs with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨h1, h2, h3, h4⟩ := foldl_entApplyK p.1 entEmpty
    simp only [entMerge]
    rw [h1, h2, h3, h4]
    have e1 : (entEmpty : EntryC).type = none := rfl
    have e2 : (entEmpty : EntryC).term = none := rfl
    have e3 : (entEmpty : EntryC).index = none := rfl
    have e4 : (entEmpty : EntryC).data = none := rfl
    rw [e1, e2, e3, e4]
    congr 1
    · cases Wire.lastVarint p.1 2 <;> rfl
    · congr 1
      · cases Wire.lastVarint p.1 3 <;> rfl
      · congr 1
        · cases Wire.lastVarint p.1 1 <;> rfl
        · cases Wire.lastLen p.1 4 <;> rfl

/-- The decoded entry's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem entDecodeC_uf {bs : List w8} {c : EntryC} (h : entDecodeC bs = some c) :
    ufWire entrySchema c.uf := by
  unfold entDecodeC entDecodeInto at h
  cases hd : Wire.decode entrySchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [entMerge, entEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

theorem known_ent (num wt : Nat) :
    Wire.known entrySchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) ∨ (num = 4 ∧ wt = 2) := by
  simp only [Wire.known, entrySchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `entDecStep` field by field (`PbModelDecodeField`'s cases) -/

theorem entDecStep_type (c : EntryC) (bs : List w8) :
    entDecStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with type := some (BitVec.ofNat 32 p.1) }, p.2) := by
  unfold entDecStep
  simp only [show Wire.known entrySchema 1 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [entApplyK, Wire.lastVarint, Wire.lastLen]

theorem entDecStep_term (c : EntryC) (bs : List w8) :
    entDecStep c 2 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with term := some (BitVec.ofNat 64 p.1) }, p.2) := by
  unfold entDecStep
  simp only [show Wire.known entrySchema 2 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [entApplyK, Wire.lastVarint, Wire.lastLen]

theorem entDecStep_index (c : EntryC) (bs : List w8) :
    entDecStep c 3 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with index := some (BitVec.ofNat 64 p.1) }, p.2) := by
  unfold entDecStep
  simp only [show Wire.known entrySchema 3 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [entApplyK, Wire.lastVarint, Wire.lastLen]

theorem entDecStep_data (c : EntryC) (bs : List w8) :
    entDecStep c 4 2 bs = (Wire.readLen bs).map fun p => ({ c with data := some p.1 }, p.2) := by
  unfold entDecStep
  simp only [show Wire.known entrySchema 4 2 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> simp [entApplyK, Wire.lastVarint, Wire.lastLen]

theorem entDecStep_unknown (c : EntryC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 0) ∨ (num = 4 ∧ wt = 2))) :
    entDecStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold entDecStep
  have : Wire.known entrySchema num wt = false := by
    cases hk : Wire.known entrySchema num wt
    · rfl
    · exact absurd ((known_ent num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `entDecStep` leaves is a suffix of its input. -/
theorem entDecStep_drop {c c' : EntryC} {num wt : Nat} {bs r : List w8}
    (h : entDecStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold entDecStep at h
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

section model
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`proto.Unmarshal`'s entry, as a model, is `entDecode`'s** (`PbEntryTypeCore.lean`, the
registered instance's `wire`). -/
theorem entDecode_eq (bs : List w8) : entDecode bs = (entDecodeC bs).map EntryC.model := by
  unfold entDecode
  rw [entDecodeRaw_eq, Option.map_map]
  rfl

end model

/-! ## The entry while it is decoded -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A proto2 optional scalar's cell, owned: `nil`, or set (possibly to zero). -/
def PbDec.cellOwn {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) :
    Option V → IProp GF
  | none => iprop(⌜p = null⌝)
  | some v => iprop(p ↦ v)

/-- A `bytes` field, owned: `nil`, or a non-nil slice holding the bytes. -/
def PbDec.bytesOwn (ds : GoSlice) : Option (List w8) → IProp GF
  | none => iprop(⌜ds = slice.nil⌝)
  | some bs => iprop(⌜ds ≠ slice.nil⌝ ∗ ds ↦* bs)

/-- **A `*raftpb.Entry` at `l` holding `c` while it is decoded**, owned whole. -/
def entDecSt (l : Loc) (c : EntryC) : IProp GF :=
  iprop(∃ v : raftpb.Entry,
    l ↦ v ∗ PbDec.cellOwn v.Term' c.term ∗ PbDec.cellOwn v.Index' c.index ∗
    PbDec.cellOwn v.Type' c.type ∗ PbDec.bytesOwn v.Data' c.data ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

theorem PbDec.cellOwn_freeze {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : (PbDec.cellOwn (GF := GF) p o) ⊢ |==> optCell p o := by
  cases o with
  | none => unfold PbDec.cellOwn optCell; iintro %H; imodintro; ipureintro; exact H
  | some x =>
    unfold PbDec.cellOwn optCell
    iintro H
    imod (typedPointsto_dfractional (GF := GF) p x).dfractional_persist _ $$ H with #H
    imodintro; iexact H

theorem PbDec.bytesOwn_freeze (ds : GoSlice) (o : Option (List w8)) :
    (PbDec.bytesOwn (GF := GF) ds o) ⊢ |==> bytesC ds o := by
  cases o with
  | none => unfold PbDec.bytesOwn bytesC; iintro %H; imodintro; ipureintro; exact H
  | some x =>
    unfold PbDec.bytesOwn bytesC
    iintro ⟨%Hnn, H⟩
    imod ownSlice_persist _ _ _ $$ H with #H
    imodintro
    isplitr
    · ipureintro; exact Hnn
    · iexact H

/-- The empty entry, from a zero struct. -/
theorem entDecSt_zero (l : Loc) :
    (l ↦ (zero_val raftpb.Entry) : IProp GF) ⊢ entDecSt l entEmpty := by
  iintro Hl
  unfold entDecSt
  iexists _
  iframe Hl
  simp only [entEmpty, PbDec.cellOwn, PbDec.bytesOwn]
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

end defs

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The decoded entry, frozen into the decoded object** (`pbEntryC`'s `decC`): its cells and
`Data` made persistent, its hidden fields put into the `protobuf` invariant. -/
theorem entDecSt_freeze (l : Loc) (c : EntryC) (hu : ufWire entrySchema c.uf) (E : CoPset) :
    entDecSt (GF := GF) l c ⊢ |={E}=> entPtsCC l (DFrac.own 1) c := by
  unfold entDecSt entPtsCC
  iintro ⟨%v, Hl, Ht, Hi, Hy, Hd, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HT, HI, HY, HD, HU, HSC, -⟩
  ihave Hpb : |={E}=> pbMsg raftpb.Entry l c.uf $$ [HS HSC HU Hu]
  · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
      rw [show PbGoType.goTy raftpb.Entry = raftpb.Entry.ty from rfl, pbSchemaOf_entry]; exact hu))
    iframe
  imod Hpb with #Hpb
  imod PbDec.cellOwn_freeze _ _ $$ Ht with #Ht
  imod PbDec.cellOwn_freeze _ _ $$ Hi with #Hi
  imod PbDec.cellOwn_freeze _ _ $$ Hy with #Hy
  imod PbDec.bytesOwn_freeze _ _ $$ Hd with #Hd
  imodintro
  iexists v.Term', v.Index', v.Type', v.Data'
  isplitr
  · ipureintro; exact Hnn
  iframe
  iframe Ht Hi Hy Hd Hpb

end freeze

end EtcdGrove
end Perennial

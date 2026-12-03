/-
**Decoding into a `walpb.Record`, as the generated `PbModelDecode`/`PbModelUnmarshal` do** (#37
stage S3c): the vocabulary of their specs.

- `recDecodeInto c bs`: `Wire.lean`'s decoder (`Wire.decode recSchema`) merged into a record holding
  `c` (`recMerge`: each known record in input order, a scalar's last one winning, `Data` a copy of the
  last one's bytes, never nil; the unknown fields appended as the decoder leaves them); `recDecodeC bs`
  from the empty record (`proto.Unmarshal`), whose model is `WalPbWire.lean`'s `recDecodeRaw bs`
  (`recDecodeRaw_eq`).
- `recStep c num wt bs`: one record's value (`PbModelDecodeField`), after its tag; `recDecodeInto_step`
  is the decoder's loop body over it.
- `recDecSt l c`: a `*walpb.Record` at `l` holding `c` while it is decoded, owned whole (its scalar
  cells owned, so that they can be written; the unknown fields with their capacity, so that they can
  be appended to); `recDecSt_freeze` makes it the decoded object `recOwnC` (`PbRecord.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecord
public import Proof.google_golang_org.protobuf.proto.WireRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.wal

namespace WalEnc

/-! ## The pure decoder, merging into a record -/

/-- A known record's value written into the record (`PbModelDecodeField`'s three known cases: a
varint numbered 1 or 2, a length-delimited value numbered 3; read off the one record as
`recDecodeRaw` reads the last one, `Wire.lastVarint`/`Wire.lastLen`). -/
def recApplyK (c : RecC) (p : Nat × Wire.FVal) : RecC :=
  { c with
    typ := ((Wire.lastVarint [p] 1).map (BitVec.ofNat 64)).or c.typ
    crc := ((Wire.lastVarint [p] 2).map (BitVec.ofNat 32)).or c.crc
    data := (Wire.lastLen [p] 3).or c.data }

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def recMerge (c : RecC) (p : List (Nat × Wire.FVal) × List w8) : RecC :=
  { p.1.foldl recApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a record holding `c`** (protobuf-go's `unmarshalPointer`, merging), or
`none` where it errs. -/
def recDecodeInto (c : RecC) (bs : List w8) : Option RecC :=
  (Wire.decode recSchema bs).map (recMerge c)

/-- The empty record (`Record{}`). -/
def recEmpty : RecC := ⟨none, none, none, []⟩

/-- **`proto.Unmarshal` into a `walpb.Record`**: what the record then holds exactly, or `none` where
it returns an error. -/
def recDecodeC (bs : List w8) : Option RecC := recDecodeInto recEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`): a
known one written into the record, any other one skipped and kept in the unknown fields (its tag
re-encoded); the record after it and the input after the value. -/
def recStep (c : RecC) (num wt : Nat) (bs : List w8) : Option (RecC × List w8) :=
  if Wire.known recSchema num wt then
    (Wire.readKnown wt bs).map fun p => (recApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem recApplyK_uf (c : RecC) (p : Nat × Wire.FVal) : (recApplyK c p).uf = c.uf := rfl

theorem foldl_recApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : RecC) (u : List w8),
    ks.foldl recApplyK { c with uf := u } = { ks.foldl recApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : recApplyK { c with uf := u } p = { recApplyK c p with uf := u } := rfl
    rw [this, ih]

theorem recDecodeInto_nil (c : RecC) : recDecodeInto c [] = some c := by
  simp [recDecodeInto, Wire.decode_nil, recMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem recDecodeInto_step (c : RecC) (bs : List w8) (hne : bs ≠ []) :
    recDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match recStep c num wt r with
          | none => none
          | some (c', r') => recDecodeInto c' r' := by
  unfold recDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold recStep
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
        simp only [Function.comp, recMerge, foldl_recApplyK_uf, List.append_assoc]

theorem getLast?_append_or {α : Type} (a b : List α) : (a ++ b).getLast? = b.getLast?.or a.getLast? := by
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

/-- A scalar's last varint record (if any), else what it was. -/
theorem foldl_recApplyK_typ (ks : List (Nat × Wire.FVal)) : ∀ (c : RecC),
    (ks.foldl recApplyK c).typ = ((Wire.lastVarint ks 1).map (BitVec.ofNat 64)).or c.typ ∧
    (ks.foldl recApplyK c).crc = ((Wire.lastVarint ks 2).map (BitVec.ofNat 32)).or c.crc ∧
    (ks.foldl recApplyK c).data = (Wire.lastLen ks 3).or c.data := by
  induction ks with
  | nil => intro c; exact ⟨rfl, rfl, rfl⟩
  | cons p ks ih =>
    intro c
    obtain ⟨h1, h2, h3⟩ := ih (recApplyK c p)
    rw [List.foldl_cons, h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩
    · rw [lastVarint_cons p ks 1, map_or_or]; rfl
    · rw [lastVarint_cons p ks 2, map_or_or]; rfl
    · rw [lastLen_cons p ks 3, or_or]; rfl

/-- **`proto.Unmarshal`'s record, read through the getters, is `recDecodeRaw`'s** (`WalPbWire.lean`). -/
theorem recDecodeRaw_eq (bs : List w8) : recDecodeRaw bs = (recDecodeC bs).map RecC.model := by
  unfold recDecodeRaw recDecodeC recDecodeInto
  cases hd : Wire.decode recSchema bs with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨h1, h2, h3⟩ := foldl_recApplyK_typ p.1 recEmpty
    simp only [RecC.model, recMerge]
    rw [h1, h2, h3]
    have e1 : recEmpty.typ = none := rfl
    have e2 : recEmpty.crc = none := rfl
    have e3 : recEmpty.data = none := rfl
    rw [e1, e2, e3]
    congr 1
    · cases Wire.lastVarint p.1 1 <;> rfl
    · cases Wire.lastVarint p.1 2 <;> rfl
    · cases Wire.lastLen p.1 3 <;> rfl

/-- The decoded record's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem recDecodeC_uf {bs : List w8} {c : RecC} (h : recDecodeC bs = some c) :
    ufWire recSchema c.uf := by
  unfold recDecodeC recDecodeInto at h
  cases hd : Wire.decode recSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [recMerge, recEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-- **`proto.Unmarshal` decodes a record's encoding back to it** (when its unknown fields are as the
decoder leaves them and its data fits). -/
theorem recDecodeC_enc (c : RecC) (hu : ufWire recSchema c.uf)
    (hd : ∀ d, c.data = some d → d.length < 2 ^ 64) : recDecodeC (recEnc c) = some c := by
  have hok : ∀ p ∈ recRecs c, Wire.RecOk recSchema p := by
    intro p hp
    rcases c with ⟨t, k, d, u⟩
    simp only [recRecs, Wire.optF, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · cases t <;> simp at hp; subst hp
      exact ⟨by simp, by simp, rfl, by simp [Wire.FVal.Fits, uint.nat]; omega⟩
    · cases k <;> simp at hp; subst hp
      exact ⟨by simp, by simp, rfl, by simp [Wire.FVal.Fits, uint.nat]; omega⟩
    · cases h : d <;> simp [h] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hd _ h⟩
  rw [recDecodeC, recDecodeInto, recEnc_wire, Wire.decode_encode hok hu]
  rcases c with ⟨t, k, d, u⟩
  cases t <;> cases k <;> cases d <;>
    simp [recRecs, Wire.optF, recMerge, recApplyK, recEmpty, uint.nat, Wire.lastVarint, Wire.lastLen]

theorem known_rec (num wt : Nat) :
    Wire.known recSchema num wt = true ↔ (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 2) := by
  simp only [Wire.known, recSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## Merging a record into another (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a `walpb.Record`): each field set in
`src` overwrites `c`'s (`Data` copied, present even if empty), `src`'s unknown fields appended. -/
def recMergeC (c src : RecC) : RecC :=
  ⟨src.typ.or c.typ, src.crc.or c.crc, src.data.or c.data, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `Record{}`) holds exactly `src`. -/
theorem recMergeC_empty (src : RecC) : recMergeC recEmpty src = src := by
  rcases src with ⟨t, k, d, u⟩
  simp [recMergeC, recEmpty, Option.or_none]

/-! ## `recStep` field by field (`PbModelDecodeField`'s cases) -/

theorem recStep_typ (c : RecC) (bs : List w8) :
    recStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with typ := some (BitVec.ofNat 64 p.1) }, p.2) := by
  unfold recStep
  simp only [show Wire.known recSchema 1 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [recApplyK, Wire.lastVarint, Wire.lastLen]

theorem recStep_crc (c : RecC) (bs : List w8) :
    recStep c 2 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with crc := some (BitVec.ofNat 32 p.1) }, p.2) := by
  unfold recStep
  simp only [show Wire.known recSchema 2 0 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> simp [recApplyK, Wire.lastVarint, Wire.lastLen]

theorem recStep_data (c : RecC) (bs : List w8) :
    recStep c 3 2 bs = (Wire.readLen bs).map fun p => ({ c with data := some p.1 }, p.2) := by
  unfold recStep
  simp only [show Wire.known recSchema 3 2 = true by decide, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> simp [recApplyK, Wire.lastVarint, Wire.lastLen]

theorem recStep_unknown (c : RecC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 0) ∨ (num = 3 ∧ wt = 2))) :
    recStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold recStep
  have : Wire.known recSchema num wt = false := by
    cases hk : Wire.known recSchema num wt
    · rfl
    · exact absurd ((known_rec num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-- What `recStep` leaves is a suffix of its input. -/
theorem recStep_drop {c c' : RecC} {num wt : Nat} {bs r : List w8}
    (h : recStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold recStep at h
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

end WalEnc

open WalEnc

/-! ## The record while it is decoded -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A proto2 optional scalar's cell, owned: `nil`, or set (possibly to zero). -/
def recCellOwn {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) : Option V → IProp GF
  | none => iprop(⌜p = null⌝)
  | some v => iprop(p ↦ v)

/-- **A `*walpb.Record` at `l` holding `c` while it is decoded**, owned whole. -/
def recDecSt (l : Loc) (c : RecC) : IProp GF :=
  iprop(∃ v : walpb.Record,
    l ↦ v ∗ recCellOwn v.Type' c.typ ∗ recCellOwn v.Crc' c.crc ∗ recBytesOwn v.Data' c.data ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

theorem recCellOwn_freeze {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : (recCellOwn (GF := GF) p o) ⊢ |==> recCell p o := by
  cases o with
  | none => unfold recCellOwn recCell; iintro %H; imodintro; ipureintro; exact H
  | some x =>
    unfold recCellOwn recCell
    iintro H
    imod (typedPointsto_dfractional (GF := GF) p x).dfractional_persist _ $$ H with #H
    imodintro; iexact H

/-- **The decoded record, frozen into the decoded object** (`recOwnC`). -/
theorem recDecSt_freeze (l : Loc) (c : RecC) (hu : ufWire recSchema c.uf) :
    recDecSt (GF := GF) l c ⊢ |==> recOwnC l c := by
  unfold recDecSt recOwnC
  iintro ⟨%v, Hl, Ht, Hc, Hd, Hu, -⟩
  imod recCellOwn_freeze _ _ $$ Ht with Ht
  imod recCellOwn_freeze _ _ $$ Hc with Hc
  imodintro
  iexists v
  iframe Hl Ht Hc Hd Hu
  ipureintro; exact hu

end defs

end EtcdGrove
end Perennial

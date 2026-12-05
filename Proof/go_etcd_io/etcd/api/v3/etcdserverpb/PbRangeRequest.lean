/-
**`etcdserverpb.RangeRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbRangeReqC`, and its owned predicates `pbRangeReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbRangeReqC` and `PbOwnedOk pbRangeReqC pbRangeReqO` are proved (`PbRangeRequestCodecOk.lean`).

- **Frozen** (`rangeReqRoC l c`): the visible fields `↦□` (`rangeReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `rangeReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`rangeReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`rangeReqOwnC_intro`).
- **Decoded** (`rangeReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity, its `bytes` fields `nil` when empty; `rangeReqDecSt_dec` makes it the decoded object
  `rangeReqDecC` (`decC`), whose `rangeReqDecC_freeze` gives the frozen object with `rangeReqBytesNil`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbBytesNil

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.RangeRequest :=
  ⟨etcdserverpb.RangeRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*RangeRequest`'s visible fields at `dq`**, the bytes fields' slices. -/
def rangeReqFields (l : Loc) (dq : DFrac) (s1 s2 : GoSlice) (c : RangeReqC) : IProp GF :=
  iprop(l.[etcdserverpb.RangeRequest, go!"Key"] ↦{dq} s1 ∗
    l.[etcdserverpb.RangeRequest, go!"RangeEnd"] ↦{dq} s2 ∗
    l.[etcdserverpb.RangeRequest, go!"Limit"] ↦{dq} c.limit ∗
    l.[etcdserverpb.RangeRequest, go!"Revision"] ↦{dq} c.revision ∗
    l.[etcdserverpb.RangeRequest, go!"SortOrder"] ↦{dq} c.sortOrder ∗
    l.[etcdserverpb.RangeRequest, go!"SortTarget"] ↦{dq} c.sortTarget ∗
    l.[etcdserverpb.RangeRequest, go!"Serializable"] ↦{dq} c.serializable ∗
    l.[etcdserverpb.RangeRequest, go!"KeysOnly"] ↦{dq} c.keysOnly ∗
    l.[etcdserverpb.RangeRequest, go!"CountOnly"] ↦{dq} c.countOnly ∗
    l.[etcdserverpb.RangeRequest, go!"MinModRevision"] ↦{dq} c.minModRevision ∗
    l.[etcdserverpb.RangeRequest, go!"MaxModRevision"] ↦{dq} c.maxModRevision ∗
    l.[etcdserverpb.RangeRequest, go!"MinCreateRevision"] ↦{dq} c.minCreateRevision ∗
    l.[etcdserverpb.RangeRequest, go!"MaxCreateRevision"] ↦{dq} c.maxCreateRevision)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def rangeReqCells (l : Loc) (c : RangeReqC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, rangeReqFields l DFrac.discard s1 s2 c ∗ s1 ↦*□ c.key ∗ s2 ↦*□ c.rangeEnd)

instance rangeReqFields_persistent (l : Loc) (s1 s2 : GoSlice) (c : RangeReqC) :
    Persistent (rangeReqFields (GF := GF) l DFrac.discard s1 s2 c) := by
  unfold rangeReqFields; infer_instance

instance rangeReqCells_persistent (l : Loc) (c : RangeReqC) : Persistent (rangeReqCells (GF := GF) l c) := by
  unfold rangeReqCells; infer_instance

instance rangeReqCells_timeless (l : Loc) (c : RangeReqC) : Timeless (rangeReqCells (GF := GF) l c) := by
  unfold rangeReqCells rangeReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem rangeReqCells_agree (l : Loc) (c1 c2 : RangeReqC) :
    rangeReqCells (GF := GF) l c1 ⊢ rangeReqCells l c2 -∗ ⌜c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.limit = c2.limit ∧ c1.revision = c2.revision ∧ c1.sortOrder = c2.sortOrder ∧ c1.sortTarget = c2.sortTarget ∧ c1.serializable = c2.serializable ∧ c1.keysOnly = c2.keysOnly ∧ c1.countOnly = c2.countOnly ∧ c1.minModRevision = c2.minModRevision ∧ c1.maxModRevision = c2.maxModRevision ∧ c1.minCreateRevision = c2.minCreateRevision ∧ c1.maxCreateRevision = c2.maxCreateRevision⌝ := by
  unfold rangeReqCells rangeReqFields
  iintro ⟨%s1, %s2, ⟨HF1, HF2, HF3, HF4, HF5, HF6, HF7, HF8, HF9, HF10, HF11, HF12, HF13⟩, HB1, HB2⟩ ⟨%s1', %s2', ⟨HF1', HF2', HF3', HF4', HF5', HF6', HF7', HF8', HF9', HF10', HF11', HF12', HF13'⟩, HB1', HB2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HF4 HF4'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ HF5 HF5'
  ihave %h6 := typedPointsto_agree_wand _ _ _ _ _ $$ HF6 HF6'
  ihave %h7 := typedPointsto_agree_wand _ _ _ _ _ $$ HF7 HF7'
  ihave %h8 := typedPointsto_agree_wand _ _ _ _ _ $$ HF8 HF8'
  ihave %h9 := typedPointsto_agree_wand _ _ _ _ _ $$ HF9 HF9'
  ihave %h10 := typedPointsto_agree_wand _ _ _ _ _ $$ HF10 HF10'
  ihave %h11 := typedPointsto_agree_wand _ _ _ _ _ $$ HF11 HF11'
  ihave %h12 := typedPointsto_agree_wand _ _ _ _ _ $$ HF12 HF12'
  ihave %h13 := typedPointsto_agree_wand _ _ _ _ _ $$ HF13 HF13'
  subst h1 h2
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB2 HB2'
  ipureintro; exact ⟨e1, e2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem rangeReqSize_congr (c1 c2 : RangeReqC) (h : c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.limit = c2.limit ∧ c1.revision = c2.revision ∧ c1.sortOrder = c2.sortOrder ∧ c1.sortTarget = c2.sortTarget ∧ c1.serializable = c2.serializable ∧ c1.keysOnly = c2.keysOnly ∧ c1.countOnly = c2.countOnly ∧ c1.minModRevision = c2.minModRevision ∧ c1.maxModRevision = c2.maxModRevision ∧ c1.minCreateRevision = c2.minCreateRevision ∧ c1.maxCreateRevision = c2.maxCreateRevision) (hu : c1.uf = c2.uf) :
    rangeReqSize c1 = rangeReqSize c2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  unfold rangeReqSize
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hu]

end defs

open Iris.ProofMode in
/-- **`RangeRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_rangeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.RangeRequest where
  cells l uf n := iprop(∃ c : RangeReqC, rangeReqCells l c ∗ ⌜c.uf = uf ∧ rangeReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := rangeReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact rangeReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_rangeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.RangeRequest l uf n =
      iprop(∃ c : RangeReqC, rangeReqCells l c ∗ ⌜c.uf = uf ∧ rangeReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*RangeRequest` holding exactly `c`** (see the file header). -/
def rangeReqRoC (l : Loc) (c : RangeReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ rangeReqCells l c ∗ pbMsg etcdserverpb.RangeRequest l c.uf ∗ ⌜ufWire rangeReqSchema c.uf⌝)

instance rangeReqRoC_persistent (l : Loc) (c : RangeReqC) : Persistent (rangeReqRoC (GF := GF) l c) := by
  unfold rangeReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbRangeReqC`'s `PbCodecOk` witness). -/
def rangeReqFresh (l : Loc) (c : RangeReqC) : IProp GF :=
  pbFresh etcdserverpb.RangeRequest l c.uf (rangeReqSize c)

instance rangeReqFresh_persistent (l : Loc) (c : RangeReqC) : Persistent (rangeReqFresh (GF := GF) l c) := by
  unfold rangeReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `RangeRequest`'s visible fields are its carrier at its size. -/
theorem rangeReqRoC_cells (l : Loc) (c : RangeReqC) :
    rangeReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.RangeRequest l c.uf (rangeReqSize c) := by
  rw [pbCells_rangeReq]
  unfold rangeReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def rangeReqOwnV (v : etcdserverpb.RangeRequest) (c : RangeReqC) : IProp GF :=
  iprop((∃ d, v.Key' ↦*{d} c.key) ∗ (∃ d, v.RangeEnd' ↦*{d} c.rangeEnd) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Limit' = c.limit ∧ v.Revision' = c.revision ∧ v.SortOrder' = c.sortOrder ∧ v.SortTarget' = c.sortTarget ∧ v.Serializable' = c.serializable ∧ v.KeysOnly' = c.keysOnly ∧ v.CountOnly' = c.countOnly ∧ v.MinModRevision' = c.minModRevision ∧ v.MaxModRevision' = c.maxModRevision ∧ v.MinCreateRevision' = c.minCreateRevision ∧ v.MaxCreateRevision' = c.maxCreateRevision ∧ ufWire rangeReqSchema c.uf⌝)

/-- **An owned `*RangeRequest` holding `c`, its size cache `sc`.** -/
def rangeReqOwnAt (l : Loc) (c : RangeReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.RangeRequest, l ↦ v ∗ rangeReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*RangeRequest` holding `c` (any size cache): `PbOwned`'s `ownC`. -/
def rangeReqOwnC (l : Loc) (c : RangeReqC) : IProp GF := iprop(∃ sc, rangeReqOwnAt l c sc)

/-- **A decoded struct's `bytes` fields are `nil` when empty** (`CopyBytesOrNil`, and the zero struct's). -/
def rangeReqNilV (v : etcdserverpb.RangeRequest) (c : RangeReqC) : Prop :=
  (c.key = [] → v.Key' = slice.nil) ∧ (c.rangeEnd = [] → v.RangeEnd' = slice.nil)

/-- **The decoded `*RangeRequest` holding `c`** (`PbModelC`'s `decC`): the owned object whose empty `bytes` fields
are `nil` (#37 (B), 2026-12-04). -/
def rangeReqDecC (l : Loc) (c : RangeReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.RangeRequest, l ↦ v ∗ rangeReqOwnV v c ∗ ⌜rangeReqNilV v c⌝)

open Iris.ProofMode in
/-- **The decoded object is owned** (`PbOwnedOk`'s first law, by `pbOwned_dec_of_ent`). -/
theorem rangeReqDecC_own (l : Loc) (c : RangeReqC) : rangeReqDecC (GF := GF) l c ⊢ rangeReqOwnC l c := by
  unfold rangeReqDecC rangeReqOwnC rangeReqOwnAt
  iintro ⟨%v, Hl, Hv, -⟩
  iexists v.sizeCache', v
  iframe Hl Hv
  ipureintro; rfl

/-- **A frozen `*RangeRequest`'s `Key` and `RangeEnd` slices, `nil` when `c`'s are empty** (persistent; what
`rangeReqDecC_freeze` gives with the frozen object: a decoded request's empty `bytes` fields are `nil`). -/
def rangeReqBytesNil (l : Loc) (c : RangeReqC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, l.[etcdserverpb.RangeRequest, go!"Key"] ↦□ s1 ∗
    l.[etcdserverpb.RangeRequest, go!"RangeEnd"] ↦□ s2 ∗
    ⌜(c.key = [] → s1 = slice.nil) ∧ (c.rangeEnd = [] → s2 = slice.nil)⌝)

instance rangeReqBytesNil_persistent (l : Loc) (c : RangeReqC) :
    Persistent (rangeReqBytesNil (GF := GF) l c) := by
  unfold rangeReqBytesNil; infer_instance

/-- Any owned `*RangeRequest` (`PbOwned`'s `anyC`). -/
def rangeReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.RangeRequest, l ↦ v)

/-- **The store of a `RangeRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def rangeReqTree (m : RangeReqC) : VTree :=
  .strct etcdserverpb.RangeRequest.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte), (go!"Limit", go.int64), (go!"Revision", go.int64), (go!"SortOrder", etcdserverpb.RangeRequest_SortOrder.ty), (go!"SortTarget", etcdserverpb.RangeRequest_SortTarget.ty), (go!"Serializable", go.bool), (go!"KeysOnly", go.bool), (go!"CountOnly", go.bool), (go!"MinModRevision", go.int64), (go!"MaxModRevision", go.int64), (go!"MinCreateRevision", go.int64), (go!"MaxCreateRevision", go.int64)]
    [bytesTree go.byte m.key, bytesTree go.byte m.rangeEnd, .leaf #m.limit, .leaf #m.revision, .leaf #m.sortOrder, .leaf #m.sortTarget, .leaf #m.serializable, .leaf #m.keysOnly, .leaf #m.countOnly, .leaf #m.minModRevision, .leaf #m.maxModRevision, .leaf #m.minCreateRevision, .leaf #m.maxCreateRevision]

open Iris.ProofMode in
/-- **`RangeRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbRangeReqM : PbModelC GF where
  ty := etcdserverpb.RangeRequest.ty
  M := RangeReqC
  ro l m := iprop(∃ c, rangeReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := rangeReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.RangeRequest))
  dec l m := iprop(∃ c, rangeReqOwnC l c ∗ ⌜id c = m⌝)
  C := RangeReqC
  roC := rangeReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(rangeReqSchema, c.uf)]
  size := rangeReqSize
  tree := rangeReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold rangeReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := rangeReqDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    isplitl
    · iapply rangeReqDecC_own; iexact H
    ipureintro; rfl

/-- **`RangeRequest`'s encoder**: `rangeReqEnc`, whose `enc_ok` is the round trip with `rangeReqEnc_length` (a
theorem: no axiom). -/
def pbRangeReqC : PbTypeC GF where
  data := pbRangeReqM
  encd := { enc := rangeReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := rangeReqEnc_length c
              have hs' : rangeReqSize c < 2 ^ 63 := hs
              have h1 : c.key.length < 2 ^ 64 := by have := rangeReqSize_key_le c; omega
              have h2 : c.rangeEnd.length < 2 ^ 64 := by have := rangeReqSize_rangeEnd_le c; omega
              refine ⟨?_, hl⟩
              show rangeReqDecodeC (rangeReqEnc c) = some c
              exact rangeReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) h1 h2 }

/-- **`RangeRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbRangeReqO : PbOwned (pbRangeReqC (GF := GF)) where
  ownC := rangeReqOwnC
  ownCFresh l c := rangeReqOwnAt l c (cacheStore (rangeReqSize c))
  anyC := rangeReqAny

@[simp] theorem pbEncC_pbRangeReqC (c : RangeReqC) : pbEncC (pbRangeReqC (GF := GF)) c = rangeReqEnc c := rfl
@[simp] theorem pbRangeReqC_ty : (pbRangeReqC (GF := GF)).data.ty = etcdserverpb.RangeRequest.ty := rfl
@[simp] theorem pbRangeReqC_roC : (pbRangeReqC (GF := GF)).data.roC = rangeReqRoC := rfl
@[simp] theorem pbRangeReqC_size : (pbRangeReqC (GF := GF)).data.size = rangeReqSize := rfl
@[simp] theorem pbRangeReqC_decC (l : Loc) (c : RangeReqC) :
    (pbRangeReqC (GF := GF)).data.decC l c = rangeReqDecC l c := rfl
@[simp] theorem pbRangeReqC_blank (l : Loc) :
    (pbRangeReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.RangeRequest)) := rfl
theorem pbRangeReqC_ufValid (c : RangeReqC) :
    (pbRangeReqC (GF := GF)).data.ufValid c ↔ ufWire rangeReqSchema c.uf := by
  simp [PbModelC.ufValid, pbRangeReqC, pbRangeReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `RangeRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem rangeReqOwnC_intro (l : Loc) (v : etcdserverpb.RangeRequest) (d1 : DFrac) (d2 : DFrac) (du : DFrac)
    (b1 : List w8) (b2 : List w8) (uf : List w8) (hu : ufWire rangeReqSchema uf) :
    l ↦ v ∗ v.Key' ↦*{d1} b1 ∗ v.RangeEnd' ↦*{d2} b2 ∗ v.unknownFields' ↦*{du} uf ⊢
      rangeReqOwnC (GF := GF) l
        ⟨b1, b2, v.Limit', v.Revision', v.SortOrder', v.SortTarget', v.Serializable', v.KeysOnly', v.CountOnly', v.MinModRevision', v.MaxModRevision', v.MinCreateRevision', v.MaxCreateRevision', uf⟩ := by
  iintro ⟨Hl, HB1, HB2, Hu⟩
  unfold rangeReqOwnC rangeReqOwnAt rangeReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 HB2 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [HB2]
    · iexists d2; iexact HB2
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem rangeReqOwnC_any (l : Loc) (c : RangeReqC) : rangeReqOwnC (GF := GF) l c ⊢ rangeReqAny l := by
  unfold rangeReqOwnC rangeReqOwnAt rangeReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem rangeReqOwnC_uf (l : Loc) (c : RangeReqC) :
    rangeReqOwnC (GF := GF) l c ⊢ ⌜ufWire rangeReqSchema c.uf⌝ := by
  unfold rangeReqOwnC rangeReqOwnAt rangeReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, %H⟩, -⟩
  ipureintro; exact H.2.2.2.2.2.2.2.2.2.2.2

open Iris.ProofMode in
theorem rangeReqOwnAt_ownC (l : Loc) (c : RangeReqC) (sc : w32) :
    rangeReqOwnAt (GF := GF) l c sc ⊢ rangeReqOwnC l c := by
  unfold rangeReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*RangeRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to); its `bytes` fields `nil` when empty (`bytesNilOwn`). -/
def rangeReqDecSt (l : Loc) (c : RangeReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.RangeRequest,
    l ↦ v ∗ bytesNilOwn v.Key' c.key ∗ bytesNilOwn v.RangeEnd' c.rangeEnd ∗ ⌜v.Limit' = c.limit ∧ v.Revision' = c.revision ∧ v.SortOrder' = c.sortOrder ∧ v.SortTarget' = c.sortTarget ∧ v.Serializable' = c.serializable ∧ v.KeysOnly' = c.keysOnly ∧ v.CountOnly' = c.countOnly ∧ v.MinModRevision' = c.minModRevision ∧ v.MaxModRevision' = c.maxModRevision ∧ v.MinCreateRevision' = c.minCreateRevision ∧ v.MaxCreateRevision' = c.maxCreateRevision⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the decoded object** (`decC`; its unknown fields valid). -/
theorem rangeReqDecSt_dec (l : Loc) (c : RangeReqC) (hu : ufWire rangeReqSchema c.uf) :
    rangeReqDecSt (GF := GF) l c ⊢ rangeReqDecC l c := by
  unfold rangeReqDecSt rangeReqDecC rangeReqOwnV bytesNilOwn
  iintro ⟨%v, Hl, ⟨HB1, %Hn1⟩, ⟨HB2, %Hn2⟩, %Hs, Hu, -⟩
  iexists v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [HB2]
    · iexists (DFrac.own 1); iexact HB2
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2.1, Hs.2.2.2.1, Hs.2.2.2.2.1, Hs.2.2.2.2.2.1, Hs.2.2.2.2.2.2.1, Hs.2.2.2.2.2.2.2.1, Hs.2.2.2.2.2.2.2.2.1, Hs.2.2.2.2.2.2.2.2.2.1, Hs.2.2.2.2.2.2.2.2.2.2, hu⟩
  · ipureintro; exact ⟨Hn1, Hn2⟩

open Iris.ProofMode in
theorem rangeReqDecSt_any (l : Loc) (c : RangeReqC) : rangeReqDecSt (GF := GF) l c ⊢ rangeReqAny l := by
  unfold rangeReqDecSt rangeReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial

/-
**`etcdserverpb.WatchCreateRequest` as a protobuf message type at its wire content** (#37 S4.3 batch G, 2026-12-04; by
the S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields; its repeated enum `Filters`
a slice held as the bytes fields' are, at `w32`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbWatchCreateReqC`, and its owned predicates `pbWatchCreateReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbWatchCreateReqC` and `PbOwnedOk pbWatchCreateReqC pbWatchCreateReqO` are proved (`PbWatchCreateRequestCodecOk.lean`).

- **Frozen** (`watchCreateReqRoC l c`): the visible fields `↦□` (`watchCreateReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `watchCreateReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`watchCreateReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`watchCreateReqOwnC_intro`).
- **Decoded** (`watchCreateReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `watchCreateReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCreateRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.WatchCreateRequest :=
  ⟨etcdserverpb.WatchCreateRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*WatchCreateRequest`'s visible fields at `dq`**, the bytes fields' slices. -/
def watchCreateReqFields (l : Loc) (dq : DFrac) (s1 s2 s3 : GoSlice) (c : WatchCreateReqC) : IProp GF :=
  iprop(l.[etcdserverpb.WatchCreateRequest, go!"Key"] ↦{dq} s1 ∗
    l.[etcdserverpb.WatchCreateRequest, go!"RangeEnd"] ↦{dq} s2 ∗
    l.[etcdserverpb.WatchCreateRequest, go!"StartRevision"] ↦{dq} c.startRevision ∗
    l.[etcdserverpb.WatchCreateRequest, go!"ProgressNotify"] ↦{dq} c.progressNotify ∗
    l.[etcdserverpb.WatchCreateRequest, go!"Filters"] ↦{dq} s3 ∗
    l.[etcdserverpb.WatchCreateRequest, go!"PrevKv"] ↦{dq} c.prevKv ∗
    l.[etcdserverpb.WatchCreateRequest, go!"WatchId"] ↦{dq} c.watchId ∗
    l.[etcdserverpb.WatchCreateRequest, go!"Fragment"] ↦{dq} c.fragment)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def watchCreateReqCells (l : Loc) (c : WatchCreateReqC) : IProp GF :=
  iprop(∃ s1 s2 s3 : GoSlice, watchCreateReqFields l DFrac.discard s1 s2 s3 c ∗ s1 ↦*□ c.key ∗ s2 ↦*□ c.rangeEnd ∗
    s3 ↦*□ c.filters)

instance watchCreateReqFields_persistent (l : Loc) (s1 s2 s3 : GoSlice) (c : WatchCreateReqC) :
    Persistent (watchCreateReqFields (GF := GF) l DFrac.discard s1 s2 s3 c) := by
  unfold watchCreateReqFields; infer_instance

instance watchCreateReqCells_persistent (l : Loc) (c : WatchCreateReqC) : Persistent (watchCreateReqCells (GF := GF) l c) := by
  unfold watchCreateReqCells; infer_instance

instance watchCreateReqCells_timeless (l : Loc) (c : WatchCreateReqC) : Timeless (watchCreateReqCells (GF := GF) l c) := by
  unfold watchCreateReqCells watchCreateReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem watchCreateReqCells_agree (l : Loc) (c1 c2 : WatchCreateReqC) :
    watchCreateReqCells (GF := GF) l c1 ⊢ watchCreateReqCells l c2 -∗ ⌜c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.startRevision = c2.startRevision ∧ c1.progressNotify = c2.progressNotify ∧ c1.filters = c2.filters ∧ c1.prevKv = c2.prevKv ∧ c1.watchId = c2.watchId ∧ c1.fragment = c2.fragment⌝ := by
  unfold watchCreateReqCells watchCreateReqFields
  iintro ⟨%s1, %s2, %s3, ⟨HF1, HF2, HF3, HF4, HF8, HF5, HF6, HF7⟩, HB1, HB2, HB3⟩
    ⟨%s1', %s2', %s3', ⟨HF1', HF2', HF3', HF4', HF8', HF5', HF6', HF7'⟩, HB1', HB2', HB3'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HF4 HF4'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ HF5 HF5'
  ihave %h6 := typedPointsto_agree_wand _ _ _ _ _ $$ HF6 HF6'
  ihave %h7 := typedPointsto_agree_wand _ _ _ _ _ $$ HF7 HF7'
  ihave %h8 := typedPointsto_agree_wand _ _ _ _ _ $$ HF8 HF8'
  subst h1 h2 h8
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB2 HB2'
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HB3 HB3'
  ipureintro; exact ⟨e1, e2, h3, h4, e3, h5, h6, h7⟩

theorem watchCreateReqSize_congr (c1 c2 : WatchCreateReqC) (h : c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.startRevision = c2.startRevision ∧ c1.progressNotify = c2.progressNotify ∧ c1.filters = c2.filters ∧ c1.prevKv = c2.prevKv ∧ c1.watchId = c2.watchId ∧ c1.fragment = c2.fragment) (hu : c1.uf = c2.uf) :
    watchCreateReqSize c1 = watchCreateReqSize c2 := by
  obtain ⟨h1, h2, h3, h4, h8, h5, h6, h7⟩ := h
  unfold watchCreateReqSize
  rw [h1, h2, h3, h4, h8, h5, h6, h7, hu]

end defs

open Iris.ProofMode in
/-- **`WatchCreateRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_watchCreateReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.WatchCreateRequest where
  cells l uf n := iprop(∃ c : WatchCreateReqC, watchCreateReqCells l c ∗ ⌜c.uf = uf ∧ watchCreateReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := watchCreateReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact watchCreateReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_watchCreateReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.WatchCreateRequest l uf n =
      iprop(∃ c : WatchCreateReqC, watchCreateReqCells l c ∗ ⌜c.uf = uf ∧ watchCreateReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*WatchCreateRequest` holding exactly `c`** (see the file header). -/
def watchCreateReqRoC (l : Loc) (c : WatchCreateReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ watchCreateReqCells l c ∗ pbMsg etcdserverpb.WatchCreateRequest l c.uf ∗ ⌜ufWire watchCreateReqSchema c.uf⌝)

instance watchCreateReqRoC_persistent (l : Loc) (c : WatchCreateReqC) : Persistent (watchCreateReqRoC (GF := GF) l c) := by
  unfold watchCreateReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbWatchCreateReqC`'s `PbCodecOk` witness). -/
def watchCreateReqFresh (l : Loc) (c : WatchCreateReqC) : IProp GF :=
  pbFresh etcdserverpb.WatchCreateRequest l c.uf (watchCreateReqSize c)

instance watchCreateReqFresh_persistent (l : Loc) (c : WatchCreateReqC) : Persistent (watchCreateReqFresh (GF := GF) l c) := by
  unfold watchCreateReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `WatchCreateRequest`'s visible fields are its carrier at its size. -/
theorem watchCreateReqRoC_cells (l : Loc) (c : WatchCreateReqC) :
    watchCreateReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.WatchCreateRequest l c.uf (watchCreateReqSize c) := by
  rw [pbCells_watchCreateReq]
  unfold watchCreateReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def watchCreateReqOwnV (v : etcdserverpb.WatchCreateRequest) (c : WatchCreateReqC) : IProp GF :=
  iprop((∃ d, v.Key' ↦*{d} c.key) ∗ (∃ d, v.RangeEnd' ↦*{d} c.rangeEnd) ∗ (∃ d, v.Filters' ↦*{d} c.filters) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.StartRevision' = c.startRevision ∧ v.ProgressNotify' = c.progressNotify ∧ v.PrevKv' = c.prevKv ∧ v.WatchId' = c.watchId ∧ v.Fragment' = c.fragment ∧ ufWire watchCreateReqSchema c.uf⌝)

/-- **An owned `*WatchCreateRequest` holding `c`, its size cache `sc`.** -/
def watchCreateReqOwnAt (l : Loc) (c : WatchCreateReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchCreateRequest, l ↦ v ∗ watchCreateReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*WatchCreateRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def watchCreateReqOwnC (l : Loc) (c : WatchCreateReqC) : IProp GF := iprop(∃ sc, watchCreateReqOwnAt l c sc)

/-- Any owned `*WatchCreateRequest` (`PbOwned`'s `anyC`). -/
def watchCreateReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.WatchCreateRequest, l ↦ v)

/-- **The store of a `WatchCreateRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def watchCreateReqTree (m : WatchCreateReqC) : VTree :=
  .strct etcdserverpb.WatchCreateRequest.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte), (go!"StartRevision", go.int64), (go!"ProgressNotify", go.bool), (go!"Filters", go.GoType.SliceType etcdserverpb.WatchCreateRequest_FilterType.ty), (go!"PrevKv", go.bool), (go!"WatchId", go.int64), (go!"Fragment", go.bool)]
    [bytesTree go.byte m.key, bytesTree go.byte m.rangeEnd, .leaf #m.startRevision, .leaf #m.progressNotify, bytesTree etcdserverpb.WatchCreateRequest_FilterType.ty m.filters, .leaf #m.prevKv, .leaf #m.watchId, .leaf #m.fragment]

open Iris.ProofMode in
/-- **`WatchCreateRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbWatchCreateReqM : PbModelC GF where
  ty := etcdserverpb.WatchCreateRequest.ty
  M := WatchCreateReqC
  ro l m := iprop(∃ c, watchCreateReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := watchCreateReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.WatchCreateRequest))
  dec l m := iprop(∃ c, watchCreateReqOwnC l c ∗ ⌜id c = m⌝)
  C := WatchCreateReqC
  roC := watchCreateReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(watchCreateReqSchema, c.uf)]
  size := watchCreateReqSize
  tree := watchCreateReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold watchCreateReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := watchCreateReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`WatchCreateRequest`'s encoder**: `watchCreateReqEnc`, whose `enc_ok` is the round trip with `watchCreateReqEnc_length` (a
theorem: no axiom). -/
def pbWatchCreateReqC : PbTypeC GF where
  data := pbWatchCreateReqM
  encd := { enc := watchCreateReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := watchCreateReqEnc_length c
              have hs' : watchCreateReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show watchCreateReqDecodeC (watchCreateReqEnc c) = some c
              exact watchCreateReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hs' }

/-- **`WatchCreateRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbWatchCreateReqO : PbOwned (pbWatchCreateReqC (GF := GF)) where
  ownC := watchCreateReqOwnC
  ownCFresh l c := watchCreateReqOwnAt l c (cacheStore (watchCreateReqSize c))
  anyC := watchCreateReqAny

@[simp] theorem pbEncC_pbWatchCreateReqC (c : WatchCreateReqC) : pbEncC (pbWatchCreateReqC (GF := GF)) c = watchCreateReqEnc c := rfl
@[simp] theorem pbWatchCreateReqC_ty : (pbWatchCreateReqC (GF := GF)).data.ty = etcdserverpb.WatchCreateRequest.ty := rfl
@[simp] theorem pbWatchCreateReqC_roC : (pbWatchCreateReqC (GF := GF)).data.roC = watchCreateReqRoC := rfl
@[simp] theorem pbWatchCreateReqC_size : (pbWatchCreateReqC (GF := GF)).data.size = watchCreateReqSize := rfl
@[simp] theorem pbWatchCreateReqC_decC (l : Loc) (c : WatchCreateReqC) :
    (pbWatchCreateReqC (GF := GF)).data.decC l c = watchCreateReqOwnC l c := rfl
@[simp] theorem pbWatchCreateReqC_blank (l : Loc) :
    (pbWatchCreateReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.WatchCreateRequest)) := rfl
theorem pbWatchCreateReqC_ufValid (c : WatchCreateReqC) :
    (pbWatchCreateReqC (GF := GF)).data.ufValid c ↔ ufWire watchCreateReqSchema c.uf := by
  simp [PbModelC.ufValid, pbWatchCreateReqC, pbWatchCreateReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `WatchCreateRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem watchCreateReqOwnC_intro (l : Loc) (v : etcdserverpb.WatchCreateRequest) (d1 : DFrac) (d2 : DFrac) (d3 : DFrac)
    (du : DFrac) (b1 : List w8) (b2 : List w8) (b3 : List w32) (uf : List w8) (hu : ufWire watchCreateReqSchema uf) :
    l ↦ v ∗ v.Key' ↦*{d1} b1 ∗ v.RangeEnd' ↦*{d2} b2 ∗ v.Filters' ↦*{d3} b3 ∗ v.unknownFields' ↦*{du} uf ⊢
      watchCreateReqOwnC (GF := GF) l
        ⟨b1, b2, v.StartRevision', v.ProgressNotify', b3, v.PrevKv', v.WatchId', v.Fragment', uf⟩ := by
  iintro ⟨Hl, HB1, HB2, HB3, Hu⟩
  unfold watchCreateReqOwnC watchCreateReqOwnAt watchCreateReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 HB2 HB3 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [HB2]
    · iexists d2; iexact HB2
    isplitl [HB3]
    · iexists d3; iexact HB3
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem watchCreateReqOwnC_any (l : Loc) (c : WatchCreateReqC) : watchCreateReqOwnC (GF := GF) l c ⊢ watchCreateReqAny l := by
  unfold watchCreateReqOwnC watchCreateReqOwnAt watchCreateReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem watchCreateReqOwnC_uf (l : Loc) (c : WatchCreateReqC) :
    watchCreateReqOwnC (GF := GF) l c ⊢ ⌜ufWire watchCreateReqSchema c.uf⌝ := by
  unfold watchCreateReqOwnC watchCreateReqOwnAt watchCreateReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, -, %H⟩, -⟩
  ipureintro; exact H.2.2.2.2.2

open Iris.ProofMode in
theorem watchCreateReqOwnAt_ownC (l : Loc) (c : WatchCreateReqC) (sc : w32) :
    watchCreateReqOwnAt (GF := GF) l c sc ⊢ watchCreateReqOwnC l c := by
  unfold watchCreateReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*WatchCreateRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def watchCreateReqDecSt (l : Loc) (c : WatchCreateReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchCreateRequest,
    l ↦ v ∗ v.Key' ↦* c.key ∗ v.RangeEnd' ↦* c.rangeEnd ∗
    v.Filters' ↦* c.filters ∗ ownSliceCap w32 v.Filters' (DFrac.own 1) ∗ ⌜v.StartRevision' = c.startRevision ∧ v.ProgressNotify' = c.progressNotify ∧ v.PrevKv' = c.prevKv ∧ v.WatchId' = c.watchId ∧ v.Fragment' = c.fragment⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem watchCreateReqDecSt_own (l : Loc) (c : WatchCreateReqC) (hu : ufWire watchCreateReqSchema c.uf) :
    watchCreateReqDecSt (GF := GF) l c ⊢ watchCreateReqOwnC l c := by
  unfold watchCreateReqDecSt watchCreateReqOwnC watchCreateReqOwnAt watchCreateReqOwnV
  iintro ⟨%v, Hl, HB1, HB2, HB3, -, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [HB2]
    · iexists (DFrac.own 1); iexact HB2
    isplitl [HB3]
    · iexists (DFrac.own 1); iexact HB3
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2.1, Hs.2.2.2.1, Hs.2.2.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem watchCreateReqDecSt_any (l : Loc) (c : WatchCreateReqC) : watchCreateReqDecSt (GF := GF) l c ⊢ watchCreateReqAny l := by
  unfold watchCreateReqDecSt watchCreateReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial

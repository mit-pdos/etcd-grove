/-
**`etcdserverpb.RangeResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbDeleteRangeResponse.lean`: a **repeated message field** and two scalars): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Kvs` (`mvccpb.KeyValue`) are always
**frozen** (`hdrRoC`, `kvRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out.

- **The carrier**: the level's four visible fields `↦□` (`Header`, `Kvs`, `More`, `Count`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `kvFz`):
  timeless, and two carriers agree structurally (`kvsFz_agree`).
- **The witness** `rangeRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `rangeRespSubFresh`), with `sync/atomic`'s initialization (as `PutResponse`'s).
- **Owned** (`rangeRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`rangeRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `kvDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.RangeResponse :=
  ⟨etcdserverpb.RangeResponse.ty⟩

theorem pbSchemaOf_rangeResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.RangeResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.RangeResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def rangeRespCells (l : Loc) (c : RangeRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.RangeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦□ ss ∗ ss ↦*□ ps ∗
    l.[etcdserverpb.RangeResponse, go!"More"] ↦□ c.more ∗
    l.[etcdserverpb.RangeResponse, go!"Count"] ↦□ c.count ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.kvs, kvFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def rangeRespSubs (l : Loc) (c : RangeRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.RangeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦□ ss ∗ ss ↦*□ ps ∗
    l.[etcdserverpb.RangeResponse, go!"More"] ↦□ c.more ∗
    l.[etcdserverpb.RangeResponse, go!"Count"] ↦□ c.count ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.kvs, kvRoC p k)

instance rangeRespCells_persistent (l : Loc) (c : RangeRespC) :
    Persistent (rangeRespCells (GF := GF) l c) := by
  unfold rangeRespCells; infer_instance

instance rangeRespSubs_persistent (l : Loc) (c : RangeRespC) :
    Persistent (rangeRespSubs (GF := GF) l c) := by
  unfold rangeRespSubs; infer_instance

instance rangeRespCells_timeless (l : Loc) (c : RangeRespC) :
    Timeless (rangeRespCells (GF := GF) l c) := by
  unfold rangeRespCells; infer_instance

open Iris.ProofMode in
theorem rangeRespCells_agree (l : Loc) (c1 c2 : RangeRespC) :
    rangeRespCells (GF := GF) l c1 ⊢ rangeRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.kvs = c2.kvs ∧ c1.more = c2.more ∧ c1.count = c2.count⌝ := by
  unfold rangeRespCells
  iintro ⟨%ph, %ss, %ps, H1, H3, H4, H5, H6, Hh, Hk⟩ ⟨%ph', %ss', %ps', H1', H3', H4', H5', H6', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e5 := typedPointsto_agree_wand _ _ _ _ _ $$ H5 H5'
  ihave %e6 := typedPointsto_agree_wand _ _ _ _ _ $$ H6 H6'
  subst e1 e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := kvsFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, a2, e5, e6⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_rangeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.RangeResponse where
  cells l uf n := iprop(∃ c : RangeRespC, rangeRespCells l c ∗ ⌜c.uf = uf ∧ rangeRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := rangeRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold rangeRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2, h1.1, h2.1]

theorem pbCells_rangeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.RangeResponse l uf n =
      iprop(∃ c : RangeRespC, rangeRespCells l c ∗ ⌜c.uf = uf ∧ rangeRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*RangeResponse` holding exactly `c`.** -/
def rangeRespRoC (l : Loc) (c : RangeRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ rangeRespSubs l c ∗ pbMsg etcdserverpb.RangeResponse l c.uf ∗
    ⌜ufWire rangeRespSchema c.uf⌝)

instance rangeRespRoC_persistent (l : Loc) (c : RangeRespC) :
    Persistent (rangeRespRoC (GF := GF) l c) := by
  unfold rangeRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def rangeRespSubFresh (ph : Loc) (ps : List Loc) (c : RangeRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.kvs, kvFresh p k)

instance rangeRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : RangeRespC) :
    Persistent (rangeRespSubFresh (GF := GF) ph ps c) := by
  unfold rangeRespSubFresh
  rcases c with ⟨_ | _, _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbRangeRespC`'s
`PbCodecOk` witness), with `sync/atomic`'s initialization (as `putRespFresh`). -/
def rangeRespFresh (l : Loc) (c : RangeRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    pbFresh etcdserverpb.RangeResponse l c.uf (rangeRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.RangeResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦□ ss ∗ ss ↦*□ ps ∗ rangeRespSubFresh ph ps c)

instance rangeRespFresh_persistent (l : Loc) (c : RangeRespC) :
    Persistent (rangeRespFresh (GF := GF) l c) := by
  unfold rangeRespFresh; infer_instance

open Iris.ProofMode in
theorem rangeRespRoC_cells (l : Loc) (c : RangeRespC) :
    rangeRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.RangeResponse l c.uf (rangeRespSize c) := by
  rw [pbCells_rangeResp]
  unfold rangeRespRoC rangeRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #H5, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold rangeRespCells
    iexists ph, ss, ps
    iframe H1 H2 H3 H4 H5
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply kvsRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*RangeResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def rangeRespOwnP (l : Loc) (c : RangeRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.RangeResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Kvs' = ss ∧ v.More' = c.more ∧ v.Count' = c.count ∧ v.sizeCache' = sc ∧
      ufWire rangeRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.kvs, kvRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*RangeResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def rangeRespOwnC (l : Loc) (c : RangeRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), rangeRespOwnP l c sc ph ss ps)

/-- An owned `*RangeResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def rangeRespOwnFresh (l : Loc) (c : RangeRespC) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      rangeRespOwnP l c (cacheStore (rangeRespSize c)) ph ss ps ∗ rangeRespSubFresh ph ps c)

/-- Any owned `*RangeResponse`. -/
def rangeRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.RangeResponse, l ↦ v)

/-- **A `*RangeResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def rangeRespDecSt (l : Loc) (c : RangeRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.RangeResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.More' = c.more ∧ v.Count' = c.count⌝ ∗
    (∃ ps : List Loc, v.Kvs' ↦* ps ∗ ownSliceCap Loc v.Kvs' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.kvs, kvDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem rangeRespDecSt_freeze (l : Loc) (c : RangeRespC) (hu : rangeRespUfValid c) (E : CoPset) :
    rangeRespDecSt (GF := GF) l c ⊢ |={E}=> rangeRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold rangeRespDecSt rangeRespOwnC rangeRespOwnP
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imod (kvsDec_freeze ps E c.kvs hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.Kvs', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, Hd.1, Hd.2, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem rangeRespDecSt_any (l : Loc) (c : RangeRespC) :
    rangeRespDecSt (GF := GF) l c ⊢ rangeRespAny l := by
  unfold rangeRespDecSt rangeRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Kvs` cloned and appended, a set `More` and a non-zero `Count` overwrite,
`src`'s unknown fields appended. -/
def rangeRespMergeC (c src : RangeRespC) : RangeRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.kvs ++ src.kvs,
   src.more || c.more,
   if src.count = 0 then c.count else src.count,
   c.uf ++ src.uf⟩

theorem rangeRespMergeC_empty (src : RangeRespC) : rangeRespMergeC rangeRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, mo, x, u⟩ <;>
    by_cases hx : x = 0 <;>
    simp only [rangeRespMergeC, rangeRespEmpty, hdrMergeC_empty, hx, ite_true, ite_false,
      List.nil_append, Option.getD_none, Bool.or_false] <;>
    (try subst hx) <;> rfl

/-- **The store of a `RangeResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none), `More`, `Count`. The unknown fields are not stored. -/
def rangeRespTree (m : RangeRespC) : VTree :=
  .strct etcdserverpb.RangeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Kvs", go.GoType.SliceType (go.GoType.PointerType mvccpb.KeyValue.ty)), (go!"More", go.bool),
     (go!"Count", go.int64)]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType mvccpb.KeyValue.ty) (m.kvs.map fun k => .ptr mvccpb.KeyValue.ty (kvTree k)),
     .leaf #m.more, .leaf #m.count]

/-- The levels of a `RangeResponse`: its own, its `Header`'s if present, each element's. -/
def rangeRespLevels (c : RangeRespC) : List (FieldSchema × List w8) :=
  (rangeRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.kvs.map fun k => (kvSchema, k.uf))

theorem rangeRespLevels_valid (c : RangeRespC) :
    (∀ p ∈ rangeRespLevels c, ufWire p.1 p.2) ↔ rangeRespUfValid c := by
  rcases c with ⟨_ | h, ks, mo, x, u⟩ <;> simp [rangeRespLevels, rangeRespUfValid]

open Iris.ProofMode in
theorem rangeRespRoC_valid (l : Loc) (c : RangeRespC) :
    rangeRespRoC (GF := GF) l c ⊢ ⌜rangeRespUfValid c⌝ := by
  unfold rangeRespRoC rangeRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := kvsRoC_valid ps c.kvs $$ Hk
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`RangeResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbRangeRespM : PbModelC GF where
  ty := etcdserverpb.RangeResponse.ty
  M := RangeRespC
  ro l m := iprop(∃ c, rangeRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := rangeRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.RangeResponse))
  dec l m := iprop(∃ c, rangeRespOwnC l c ∗ ⌜id c = m⌝)
  C := RangeRespC
  roC := rangeRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := rangeRespLevels
  size := rangeRespSize
  tree := rangeRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := rangeRespRoC_valid l c $$ H
    ipureintro
    exact (rangeRespLevels_valid c).2 Hu
  decC := rangeRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`RangeResponse`'s encoder**: `rangeRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbRangeRespC : PbTypeC GF where
  data := pbRangeRespM
  encd := { enc := rangeRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨rangeRespDecodeC_enc c ((rangeRespLevels_valid c).1 hu) hs, rangeRespEnc_length c⟩ }

/-- **`RangeResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbRangeRespO : PbOwned (pbRangeRespC (GF := GF)) where
  ownC := rangeRespOwnC
  ownCFresh := rangeRespOwnFresh
  anyC := rangeRespAny

@[simp] theorem pbEncC_pbRangeRespC (c : RangeRespC) :
    pbEncC (pbRangeRespC (GF := GF)) c = rangeRespEnc c := rfl
@[simp] theorem pbRangeRespC_ty :
    (pbRangeRespC (GF := GF)).data.ty = etcdserverpb.RangeResponse.ty := rfl
@[simp] theorem pbRangeRespC_roC : (pbRangeRespC (GF := GF)).data.roC = rangeRespRoC := rfl
@[simp] theorem pbRangeRespC_size : (pbRangeRespC (GF := GF)).data.size = rangeRespSize := rfl
@[simp] theorem pbRangeRespC_decC (l : Loc) (c : RangeRespC) :
    (pbRangeRespC (GF := GF)).data.decC l c = rangeRespOwnC l c := rfl
@[simp] theorem pbRangeRespC_blank (l : Loc) :
    (pbRangeRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.RangeResponse)) := rfl
theorem pbRangeRespC_ufValid (c : RangeRespC) :
    (pbRangeRespC (GF := GF)).data.ufValid c ↔ rangeRespUfValid c := rangeRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `RangeResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Kvs` frozen first. -/
theorem rangeRespOwnC_intro (l : Loc) (v : etcdserverpb.RangeResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List KvC) (ds du : DFrac) (uf : List w8) (hu : ufWire rangeRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Kvs' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, kvRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      rangeRespOwnC (GF := GF) l ⟨oh, ks, v.More', v.Count', uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold rangeRespOwnC rangeRespOwnP
  iexists v.sizeCache', v.Header', v.Kvs', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial

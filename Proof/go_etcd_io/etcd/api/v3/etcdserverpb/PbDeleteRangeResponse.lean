/-
**`etcdserverpb.DeleteRangeResponse` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03;
by the S4.1 recipe, from `PbCompactionResponse.lean` with a varint and a **repeated message field**): its
sub-messages `Header` (`ResponseHeader`) and the elements of `PrevKvs` (`mvccpb.KeyValue`) are always
**frozen** (`hdrRoC`, `kvRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out.

- **The carrier**: the level's three visible fields `↦□` (`Header`, `Deleted`, `PrevKvs`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `kvFz`):
  timeless, and two carriers agree structurally (`kvsFz_agree`).
- **The witness** `delRangeRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `delRangeRespSubFresh`).
- **Owned** (`delRangeRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`delRangeRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `kvDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DeleteRangeResponse :=
  ⟨etcdserverpb.DeleteRangeResponse.ty⟩

theorem pbSchemaOf_delRangeResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.DeleteRangeResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.DeleteRangeResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### Lists of `KeyValue`s (shared with `RangeResponse`) -/

instance kvFz_persistent (p : Loc) (k : KvC) : Persistent (kvFz (GF := GF) p k) := by
  unfold kvFz; infer_instance

instance kvFz_timeless (p : Loc) (k : KvC) : Timeless (kvFz (GF := GF) p k) := by
  unfold kvFz kvCells kvFields; infer_instance

open Iris.ProofMode in
theorem kvFz_agree (p : Loc) (k1 k2 : KvC) : kvFz (GF := GF) p k1 ⊢ kvFz p k2 -∗ ⌜k1 = k2⌝ := by
  have := optKvFz_agree (GF := GF) p (some k1) (some k2)
  simp only [optKvFz] at this
  iintro H1 H2
  ihave %h := this $$ H1 H2
  ipureintro; simpa using h

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem kvsFz_agree (ps : List Loc) : ∀ ks1 ks2 : List KvC,
    ([∗list] p;k ∈ ps;ks1, kvFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, kvFz p k) -∗ ⌜ks1 = ks2⌝ := by
  induction ps with
  | nil =>
    intro ks1 ks2
    iintro H1 H2
    ihave %h1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
    ihave %h2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
    ipureintro; rw [h1, h2]
  | cons p ps ih =>
    intro ks1 ks2
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%k1, %ks1', %e1, H1, H1s⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%k2, %ks2', %e2, H2, H2s⟩
    ihave %a := kvFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem kvsRoC_fz (ps : List Loc) (ks : List KvC) :
    ([∗list] p;k ∈ ps;ks, kvRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, kvFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  have := optKv_fz (GF := GF) p (some k)
  simpa [optKv, optKvFz] using this

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem kvsRoC_valid (ps : List Loc) : ∀ ks : List KvC,
    ([∗list] p;k ∈ ps;ks, kvRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire kvSchema k.uf⌝ := by
  induction ps with
  | nil =>
    intro ks
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    ipureintro; subst h; intro k hk; cases hk
  | cons p ps ih =>
    intro ks
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    ihave %a := ih ks' $$ Hs
    iunfold kvRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `kvDecSt_freeze`). -/
theorem kvsDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List KvC, (∀ k ∈ ks, ufWire kvSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, kvDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, kvRoC p k := by
  induction ps with
  | nil =>
    intro ks _
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons p ps ih =>
    intro ks hu
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    subst e
    imod (kvDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def delRangeRespCells (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.DeleteRangeResponse, go!"Deleted"] ↦□ c.deleted ∗
    l.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.prevKvs, kvFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def delRangeRespSubs (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.DeleteRangeResponse, go!"Deleted"] ↦□ c.deleted ∗
    l.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.prevKvs, kvRoC p k)

instance delRangeRespCells_persistent (l : Loc) (c : DelRangeRespC) :
    Persistent (delRangeRespCells (GF := GF) l c) := by
  unfold delRangeRespCells; infer_instance

instance delRangeRespSubs_persistent (l : Loc) (c : DelRangeRespC) :
    Persistent (delRangeRespSubs (GF := GF) l c) := by
  unfold delRangeRespSubs; infer_instance

instance delRangeRespCells_timeless (l : Loc) (c : DelRangeRespC) :
    Timeless (delRangeRespCells (GF := GF) l c) := by
  unfold delRangeRespCells; infer_instance

open Iris.ProofMode in
theorem delRangeRespCells_agree (l : Loc) (c1 c2 : DelRangeRespC) :
    delRangeRespCells (GF := GF) l c1 ⊢ delRangeRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.deleted = c2.deleted ∧ c1.prevKvs = c2.prevKvs⌝ := by
  unfold delRangeRespCells
  iintro ⟨%ph, %ss, %ps, H1, H2, H3, H4, Hh, Hk⟩ ⟨%ph', %ss', %ps', H1', H2', H3', H4', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1 e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := kvsFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, e2, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_delRangeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DeleteRangeResponse where
  cells l uf n := iprop(∃ c : DelRangeRespC, delRangeRespCells l c ∗ ⌜c.uf = uf ∧ delRangeRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := delRangeRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold delRangeRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2, h1.1, h2.1]

theorem pbCells_delRangeResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DeleteRangeResponse l uf n =
      iprop(∃ c : DelRangeRespC, delRangeRespCells l c ∗ ⌜c.uf = uf ∧ delRangeRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DeleteRangeResponse` holding exactly `c`.** -/
def delRangeRespRoC (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ delRangeRespSubs l c ∗ pbMsg etcdserverpb.DeleteRangeResponse l c.uf ∗
    ⌜ufWire delRangeRespSchema c.uf⌝)

instance delRangeRespRoC_persistent (l : Loc) (c : DelRangeRespC) :
    Persistent (delRangeRespRoC (GF := GF) l c) := by
  unfold delRangeRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def delRangeRespSubFresh (ph : Loc) (ps : List Loc) (c : DelRangeRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.prevKvs, kvFresh p k)

instance delRangeRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : DelRangeRespC) :
    Persistent (delRangeRespSubFresh (GF := GF) ph ps c) := by
  unfold delRangeRespSubFresh
  rcases c with ⟨_ | _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbDelRangeRespC`'s
`PbCodecOk` witness). -/
def delRangeRespFresh (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.DeleteRangeResponse l c.uf (delRangeRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ ss ∗ ss ↦*□ ps ∗ delRangeRespSubFresh ph ps c)

instance delRangeRespFresh_persistent (l : Loc) (c : DelRangeRespC) :
    Persistent (delRangeRespFresh (GF := GF) l c) := by
  unfold delRangeRespFresh; infer_instance

open Iris.ProofMode in
theorem delRangeRespRoC_cells (l : Loc) (c : DelRangeRespC) :
    delRangeRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.DeleteRangeResponse l c.uf (delRangeRespSize c) := by
  rw [pbCells_delRangeResp]
  unfold delRangeRespRoC delRangeRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold delRangeRespCells
    iexists ph, ss, ps
    iframe H1 H2 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply kvsRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*DeleteRangeResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def delRangeRespOwnP (l : Loc) (c : DelRangeRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.DeleteRangeResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Deleted' = c.deleted ∧ v.PrevKvs' = ss ∧ v.sizeCache' = sc ∧
      ufWire delRangeRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.prevKvs, kvRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*DeleteRangeResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def delRangeRespOwnC (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), delRangeRespOwnP l c sc ph ss ps)

/-- An owned `*DeleteRangeResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def delRangeRespOwnFresh (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      delRangeRespOwnP l c (cacheStore (delRangeRespSize c)) ph ss ps ∗ delRangeRespSubFresh ph ps c)

/-- Any owned `*DeleteRangeResponse`. -/
def delRangeRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DeleteRangeResponse, l ↦ v)

/-- **A `*DeleteRangeResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def delRangeRespDecSt (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DeleteRangeResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.Deleted' = c.deleted⌝ ∗
    (∃ ps : List Loc, v.PrevKvs' ↦* ps ∗ ownSliceCap Loc v.PrevKvs' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.prevKvs, kvDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem delRangeRespDecSt_freeze (l : Loc) (c : DelRangeRespC) (hu : delRangeRespUfValid c) (E : CoPset) :
    delRangeRespDecSt (GF := GF) l c ⊢ |={E}=> delRangeRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold delRangeRespDecSt delRangeRespOwnC delRangeRespOwnP
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imod (kvsDec_freeze ps E c.prevKvs hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.PrevKvs', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, Hd, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

/-- **The decoded `*DeleteRangeResponse` holding `c`** (`PbModelC`'s `decC`): the struct and its sub-messages owned whole
(`delRangeRespDecSt`: the decoder's and `Clone`'s own allocations), every level's unknown fields valid. The receiver may
keep its key-values' cells (`client.delRespMsgK`). -/
def delRangeRespDecC (l : Loc) (c : DelRangeRespC) : IProp GF :=
  iprop(delRangeRespDecSt l c ∗ ⌜delRangeRespUfValid c⌝)

open Iris.ProofMode in
/-- **The decoded object, its sub-messages frozen, is an owned one** (`PbOwnedOk`'s first law). -/
theorem delRangeRespDecC_own (l : Loc) (c : DelRangeRespC) (E : CoPset) :
    delRangeRespDecC (GF := GF) l c ⊢ |={E}=> delRangeRespOwnC l c := by
  unfold delRangeRespDecC
  iintro ⟨H, %Hu⟩
  iapply (delRangeRespDecSt_freeze l c Hu E)
  iexact H

open Iris.ProofMode in
theorem delRangeRespDecSt_any (l : Loc) (c : DelRangeRespC) :
    delRangeRespDecSt (GF := GF) l c ⊢ delRangeRespAny l := by
  unfold delRangeRespDecSt delRangeRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero `Deleted` overwrites, each element of `src`'s `PrevKvs` cloned and appended, `src`'s
unknown fields appended. -/
def delRangeRespMergeC (c src : DelRangeRespC) : DelRangeRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.deleted = 0 then c.deleted else src.deleted,
   c.prevKvs ++ src.prevKvs,
   c.uf ++ src.uf⟩

theorem delRangeRespMergeC_empty (src : DelRangeRespC) : delRangeRespMergeC delRangeRespEmpty src = src := by
  rcases src with ⟨_ | h, x, ks, u⟩ <;>
    by_cases hx : x = 0 <;>
    simp only [delRangeRespMergeC, delRangeRespEmpty, hdrMergeC_empty, hx, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst hx) <;> rfl

/-- **The store of a `DeleteRangeResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`Deleted`, each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def delRangeRespTree (m : DelRangeRespC) : VTree :=
  .strct etcdserverpb.DeleteRangeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Deleted", go.int64),
     (go!"PrevKvs", go.GoType.SliceType (go.GoType.PointerType mvccpb.KeyValue.ty))]
    [optHdrTree m.header, .leaf #m.deleted,
     sliceTree (go.GoType.PointerType mvccpb.KeyValue.ty) (m.prevKvs.map fun k => .ptr mvccpb.KeyValue.ty (kvTree k))]

/-- The levels of a `DeleteRangeResponse`: its own, its `Header`'s if present, each element's. -/
def delRangeRespLevels (c : DelRangeRespC) : List (FieldSchema × List w8) :=
  (delRangeRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.prevKvs.map fun k => (kvSchema, k.uf))

theorem delRangeRespLevels_valid (c : DelRangeRespC) :
    (∀ p ∈ delRangeRespLevels c, ufWire p.1 p.2) ↔ delRangeRespUfValid c := by
  rcases c with ⟨_ | h, x, ks, u⟩ <;> simp [delRangeRespLevels, delRangeRespUfValid]

open Iris.ProofMode in
theorem delRangeRespRoC_valid (l : Loc) (c : DelRangeRespC) :
    delRangeRespRoC (GF := GF) l c ⊢ ⌜delRangeRespUfValid c⌝ := by
  unfold delRangeRespRoC delRangeRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := kvsRoC_valid ps c.prevKvs $$ Hk
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`DeleteRangeResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDelRangeRespM : PbModelC GF where
  ty := etcdserverpb.DeleteRangeResponse.ty
  M := DelRangeRespC
  ro l m := iprop(∃ c, delRangeRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := delRangeRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DeleteRangeResponse))
  dec l m := iprop(∃ c, delRangeRespDecC l c ∗ ⌜id c = m⌝)
  C := DelRangeRespC
  roC := delRangeRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := delRangeRespLevels
  size := delRangeRespSize
  tree := delRangeRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := delRangeRespRoC_valid l c $$ H
    ipureintro
    exact (delRangeRespLevels_valid c).2 Hu
  decC := delRangeRespDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DeleteRangeResponse`'s encoder**: `delRangeRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbDelRangeRespC : PbTypeC GF where
  data := pbDelRangeRespM
  encd := { enc := delRangeRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨delRangeRespDecodeC_enc c ((delRangeRespLevels_valid c).1 hu) hs, delRangeRespEnc_length c⟩ }

/-- **`DeleteRangeResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDelRangeRespO : PbOwned (pbDelRangeRespC (GF := GF)) where
  ownC := delRangeRespOwnC
  ownCFresh := delRangeRespOwnFresh
  anyC := delRangeRespAny

@[simp] theorem pbEncC_pbDelRangeRespC (c : DelRangeRespC) :
    pbEncC (pbDelRangeRespC (GF := GF)) c = delRangeRespEnc c := rfl
@[simp] theorem pbDelRangeRespC_ty :
    (pbDelRangeRespC (GF := GF)).data.ty = etcdserverpb.DeleteRangeResponse.ty := rfl
@[simp] theorem pbDelRangeRespC_roC : (pbDelRangeRespC (GF := GF)).data.roC = delRangeRespRoC := rfl
@[simp] theorem pbDelRangeRespC_size : (pbDelRangeRespC (GF := GF)).data.size = delRangeRespSize := rfl
@[simp] theorem pbDelRangeRespC_decC (l : Loc) (c : DelRangeRespC) :
    (pbDelRangeRespC (GF := GF)).data.decC l c = delRangeRespDecC l c := rfl
@[simp] theorem pbDelRangeRespC_blank (l : Loc) :
    (pbDelRangeRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DeleteRangeResponse)) := rfl
theorem pbDelRangeRespC_ufValid (c : DelRangeRespC) :
    (pbDelRangeRespC (GF := GF)).data.ufValid c ↔ delRangeRespUfValid c := delRangeRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `DeleteRangeResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `PrevKvs` frozen first. -/
theorem delRangeRespOwnC_intro (l : Loc) (v : etcdserverpb.DeleteRangeResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List KvC) (ds du : DFrac) (uf : List w8) (hu : ufWire delRangeRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.PrevKvs' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, kvRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      delRangeRespOwnC (GF := GF) l ⟨oh, v.Deleted', ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold delRangeRespOwnC delRangeRespOwnP
  iexists v.sizeCache', v.Header', v.PrevKvs', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial

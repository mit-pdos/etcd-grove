/-
**`raxos.replica.src.DecideResponse` as a protobuf message type at its wire content** (#37 S4 QuePaxa, 2026-12-04,
pb37-h-qpx2; `PbDecisions.lean` with nested elements: the elements
`DecideResponse_ClientBatch`es, each holding `SingleMessage`s of its own): the elements of `ClientBatches` are always **frozen** (`qpDrBatchRoC`), in the
frozen message and in the owned one alike; the decoder and `Clone` freeze the elements they build before
handing the message out. A content **marshals** iff every element does (its `Id` and its messages valid UTF-8).

- **The carrier**: the level's visible field `↦□` (`ClientBatches`), the slice's element pointers `↦*□`,
  each element's frozen fields (`qpDrBatchFz`): timeless, and two carriers agree structurally
  (`qpDrBatchesFz_agree`).
- **The witness** `qpDecRespFresh l c`: the level's flag and every element's (`qpDecRespSubFresh`).
- **Owned** (`qpDecRespOwnP l c sc ss ps`): the struct at `1`, its slice `ss` holding the element pointers `ps`
  at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`qpDecRespDecSt`): the struct and every element owned whole (`qpDrBatchDecSt`), the slice owned
  with its capacity (the decoder appends to it).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeGuard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.DecideResponse :=
  ⟨raxos.replica.src.DecideResponse.ty⟩

theorem pbSchemaOf_qpDrBatch [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### A `DecideResponse_ClientBatch` element (as `Decisions`' slot elements, the element holding frozen
`SingleMessage`s of its own) -/

/-- **A `DecideResponse_ClientBatch`'s frozen fields, its elements' frozen fields and its unknown fields** (its
frozen object without the hidden-field invariants: timeless, what the parent's carrier holds). -/
def qpDrBatchFz (p : Loc) (k : QpDrBatchC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpDrBatchCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.DecideResponse_ClientBatch, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem qpDrBatchRoC_fz (p : Loc) (k : QpDrBatchC) : qpDrBatchRoC (GF := GF) p k ⊢ qpDrBatchFz p k := by
  unfold qpDrBatchRoC qpDrBatchFz pbMsg qpDrBatchSubs qpDrBatchCells
  iintro ⟨%Hp, ⟨%ss, %ps, #H1, #H2, #H3, #H4, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexists ss, ps
    iframe H1 H2 H3 H4
    iapply qpDrSinglesRoC_fz; iexact Hk
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
/-- **A decoded `DecideResponse_ClientBatch`, frozen**: its `SingleMessage`s frozen first
(`qpDrSinglesDec_freeze`), then its fields persisted and its invariant allocated. -/
theorem qpDrBatchDecSt_freezeRo (l : Loc) (c : QpDrBatchC) (hu : qpDrBatchUfValid c) (E : CoPset) :
    qpDrBatchDecSt (GF := GF) l c ⊢ |={E}=> qpDrBatchRoC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpDrBatchDecSt qpDrBatchRoC qpDrBatchSubs
  iintro ⟨%v, Hl, %Hv, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpDrSinglesDec_freeze ps E c.msgs hu2) $$ Hks with #Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1, ms, a3⟩
  simp only at Hv ⊢
  obtain ⟨h1, h3⟩ := Hv
  subst h1 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Sender with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Messages with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Id with #H3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc raxos.replica.src.DecideResponse_ClientBatch l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch.ty) c.uf
        rw [pbSchemaOf_qpDrBatch]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ms, ps
    iframe H1 H2 H3 Hps Hks
  isplitr
  · iexact Hpb
  ipureintro; exact hu0

/-! ### Lists of `DecideResponse_ClientBatch`es -/

instance qpDrBatchFz_persistent (p : Loc) (k : QpDrBatchC) : Persistent (qpDrBatchFz (GF := GF) p k) := by
  unfold qpDrBatchFz; infer_instance

instance qpDrBatchFz_timeless (p : Loc) (k : QpDrBatchC) : Timeless (qpDrBatchFz (GF := GF) p k) := by
  unfold qpDrBatchFz; infer_instance

open Iris.ProofMode in
theorem qpDrBatchFz_agree (p : Loc) (k1 k2 : QpDrBatchC) : qpDrBatchFz (GF := GF) p k1 ⊢ qpDrBatchFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold qpDrBatchFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := qpDrBatchCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2, a3⟩ := Ha
  rcases k1 with ⟨_, _, _, _⟩
  rcases k2 with ⟨_, _, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem qpDrBatchesFz_agree (ps : List Loc) : ∀ ks1 ks2 : List QpDrBatchC,
    ([∗list] p;k ∈ ps;ks1, qpDrBatchFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, qpDrBatchFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := qpDrBatchFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem qpDrBatchesRoC_fz (ps : List Loc) (ks : List QpDrBatchC) :
    ([∗list] p;k ∈ ps;ks, qpDrBatchRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, qpDrBatchFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact qpDrBatchRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields, at every level, are valid. -/
theorem qpDrBatchesRoC_valid (ps : List Loc) : ∀ ks : List QpDrBatchC,
    ([∗list] p;k ∈ ps;ks, qpDrBatchRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, qpDrBatchUfValid k⌝ := by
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
    ihave %Hu := qpDrBatchRoC_valid p k $$ H1
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `qpDrBatchDecSt_freezeRo`). -/
theorem qpDrBatchesDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List QpDrBatchC, (∀ k ∈ ks, qpDrBatchUfValid k) →
    ([∗list] p;k ∈ ps;ks, qpDrBatchDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, qpDrBatchRoC p k := by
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
    imod (qpDrBatchDecSt_freezeRo p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible field frozen, with its elements' frozen fields** (the carrier). -/
def qpDecRespCells (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.DecideResponse, go!"ClientBatches"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.batches, qpDrBatchFz p k)

/-- **The level's visible field frozen, with its frozen elements.** -/
def qpDecRespSubs (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.DecideResponse, go!"ClientBatches"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.batches, qpDrBatchRoC p k)

instance qpDecRespCells_persistent (l : Loc) (c : QpDecRespC) :
    Persistent (qpDecRespCells (GF := GF) l c) := by
  unfold qpDecRespCells; infer_instance

instance qpDecRespSubs_persistent (l : Loc) (c : QpDecRespC) :
    Persistent (qpDecRespSubs (GF := GF) l c) := by
  unfold qpDecRespSubs; infer_instance

instance qpDecRespCells_timeless (l : Loc) (c : QpDecRespC) :
    Timeless (qpDecRespCells (GF := GF) l c) := by
  unfold qpDecRespCells; infer_instance

open Iris.ProofMode in
theorem qpDecRespCells_agree (l : Loc) (c1 c2 : QpDecRespC) :
    qpDecRespCells (GF := GF) l c1 ⊢ qpDecRespCells l c2 -∗ ⌜c1.batches = c2.batches⌝ := by
  unfold qpDecRespCells
  iintro ⟨%ss, %ps, H3, H4, Hk⟩ ⟨%ss', %ps', H3', H4', Hk'⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a2 := qpDrBatchesFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact a2

end defs

open Iris.ProofMode in
instance pbLevelCells_qpDecResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.DecideResponse where
  cells l uf n := iprop(∃ c : QpDecRespC, qpDecRespCells l c ∗ ⌜c.uf = uf ∧ qpDecRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpDecRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold qpDecRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_qpDecResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.DecideResponse l uf n =
      iprop(∃ c : QpDecRespC, qpDecRespCells l c ∗ ⌜c.uf = uf ∧ qpDecRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DecideResponse` holding exactly `c`.** -/
def qpDecRespRoC (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpDecRespSubs l c ∗ pbMsg raxos.replica.src.DecideResponse l c.uf ∗
    ⌜ufWire qpDecRespSchema c.uf⌝)

instance qpDecRespRoC_persistent (l : Loc) (c : QpDecRespC) :
    Persistent (qpDecRespRoC (GF := GF) l c) := by
  unfold qpDecRespRoC; infer_instance

/-- The elements' size caches fresh, for good. -/
def qpDecRespSubFresh (ps : List Loc) (c : QpDecRespC) : IProp GF :=
  iprop([∗list] p;k ∈ ps;c.batches, guardF (qpDrBatchSize k) (qpDrBatchFresh p k))

instance qpDecRespSubFresh_persistent (ps : List Loc) (c : QpDecRespC) :
    Persistent (qpDecRespSubFresh (GF := GF) ps c) := by
  unfold qpDecRespSubFresh; infer_instance

/-- **The size caches of the frozen message and its elements fresh, for good** (`pbQpDecRespC`'s `PbCodecOk`
witness). -/
def qpDecRespFresh (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(guardF (qpDecRespSize c) (pbFresh raxos.replica.src.DecideResponse l c.uf (qpDecRespSize c)) ∗
    ∃ (ss : GoSlice) (ps : List Loc), l.[raxos.replica.src.DecideResponse, go!"ClientBatches"] ↦□ ss ∗
      ss ↦*□ ps ∗ qpDecRespSubFresh ps c)

instance qpDecRespFresh_persistent (l : Loc) (c : QpDecRespC) :
    Persistent (qpDecRespFresh (GF := GF) l c) := by
  unfold qpDecRespFresh; infer_instance

open Iris.ProofMode in
theorem qpDecRespRoC_cells (l : Loc) (c : QpDecRespC) :
    qpDecRespRoC (GF := GF) l c ⊢
      pbCells raxos.replica.src.DecideResponse l c.uf (qpDecRespSize c) := by
  rw [pbCells_qpDecResp]
  unfold qpDecRespRoC qpDecRespSubs
  iintro ⟨-, ⟨%ss, %ps, #H3, #H4, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold qpDecRespCells
    iexists ss, ps
    iframe H3 H4
    iapply qpDrBatchesRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*DecideResponse` holding `c`**, its cache `sc`, its slice `ss` of frozen elements `ps`. -/
def qpDecRespOwnP (l : Loc) (c : QpDecRespC) (sc : w32) (ss : GoSlice) (ps : List Loc) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideResponse, l ↦ v ∗
    ⌜v.ClientBatches' = ss ∧ v.sizeCache' = sc ∧ ufWire qpDecRespSchema c.uf⌝ ∗
    (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.batches, qpDrBatchRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*DecideResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def qpDecRespOwnC (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ss : GoSlice) (ps : List Loc), qpDecRespOwnP l c sc ss ps)

/-- An owned `*DecideResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def qpDecRespOwnFresh (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
      qpDecRespOwnP l c (cacheStore (qpDecRespSize c)) ss ps ∗ qpDecRespSubFresh ps c)

/-- Any owned `*DecideResponse`. -/
def qpDecRespAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.DecideResponse, l ↦ v)

/-- **A `*DecideResponse` at `l` holding `c` while it is decoded or merged into**, its elements and its slice
owned. -/
def qpDecRespDecSt (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideResponse,
    l ↦ v ∗
    (∃ ps : List Loc, v.ClientBatches' ↦* ps ∗ ownSliceCap Loc v.ClientBatches' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.batches, qpDrBatchDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its elements frozen**: the owned object. -/
theorem qpDecRespDecSt_freeze (l : Loc) (c : QpDecRespC) (hu : qpDecRespUfValid c) (E : CoPset) :
    qpDecRespDecSt (GF := GF) l c ⊢ |={E}=> qpDecRespOwnC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpDecRespDecSt qpDecRespOwnC qpDecRespOwnP
  iintro ⟨%v, Hl, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpDrBatchesDec_freeze ps E c.batches hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.ClientBatches', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem qpDecRespDecSt_any (l : Loc) (c : QpDecRespC) :
    qpDecRespDecSt (GF := GF) l c ⊢ qpDecRespAny l := by
  unfold qpDecRespDecSt qpDecRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): each element of `src`'s `ClientBatches` cloned and
appended, `src`'s unknown fields appended. -/
def qpDecRespMergeC (c src : QpDecRespC) : QpDecRespC :=
  ⟨c.batches ++ src.batches, c.uf ++ src.uf⟩

theorem qpDecRespMergeC_empty (src : QpDecRespC) : qpDecRespMergeC qpDecRespEmpty src = src := by
  rcases src with ⟨ks, u⟩
  simp only [qpDecRespMergeC, qpDecRespEmpty, List.nil_append]

/-- **The store of a `DecideResponse`** (`Store.lean`): each element a pointer to its store (`nil` if none). The
unknown fields are not stored. -/
def qpDecRespTree (m : QpDecRespC) : VTree :=
  .strct raxos.replica.src.DecideResponse.ty
    [(go!"ClientBatches", go.GoType.SliceType (go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch.ty))]
    [sliceTree (go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch.ty)
      (m.batches.map fun k => .ptr raxos.replica.src.DecideResponse_ClientBatch.ty (qpDrBatchTree k))]

/-- The levels of a `DecideResponse`: its own, each element's. -/
def qpDecRespLevels (c : QpDecRespC) : List (FieldSchema × List w8) :=
  (qpDecRespSchema, c.uf) :: c.batches.flatMap qpDrBatchLevels

theorem qpDecRespLevels_valid (c : QpDecRespC) :
    (∀ p ∈ qpDecRespLevels c, ufWire p.1 p.2) ↔ qpDecRespUfValid c := by
  rcases c with ⟨ks, u⟩
  simp only [qpDecRespLevels, qpDecRespUfValid, List.forall_mem_cons, ← qpDrBatchLevels_valid]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun k hk p hp => h1 p (List.mem_flatMap.2 ⟨k, hk, hp⟩)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun p hp => ?_⟩
    obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
    exact h1 k hk p hp

open Iris.ProofMode in
theorem qpDecRespRoC_valid (l : Loc) (c : QpDecRespC) :
    qpDecRespRoC (GF := GF) l c ⊢ ⌜qpDecRespUfValid c⌝ := by
  unfold qpDecRespRoC qpDecRespSubs
  iintro ⟨-, ⟨%ss, %ps, -, -, Hk⟩, -, %Hu⟩
  ihave %H2 := qpDrBatchesRoC_valid ps c.batches $$ Hk
  ipureintro; exact ⟨Hu, H2⟩

open Iris.ProofMode in
/-- **`DecideResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpDecRespM : PbModelC GF where
  ty := raxos.replica.src.DecideResponse.ty
  M := QpDecRespC
  ro l m := iprop(∃ c, qpDecRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ k ∈ m.batches, models_lab.pbcodec.utf8Valid k.id = true ∧
        ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true
  wire m bs := qpDecRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.DecideResponse))
  dec l m := iprop(∃ c, qpDecRespOwnC l c ∗ ⌜id c = m⌝)
  C := QpDecRespC
  roC := qpDecRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := qpDecRespLevels
  size := qpDecRespSize
  tree := qpDecRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := qpDecRespRoC_valid l c $$ H
    ipureintro
    exact (qpDecRespLevels_valid c).2 Hu
  decC := qpDecRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DecideResponse`'s encoder**: `qpDecRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbQpDecRespC : PbTypeC GF where
  data := pbQpDecRespM
  encd := { enc := qpDecRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨qpDecRespDecodeC_enc c ((qpDecRespLevels_valid c).1 hu) hm hs, qpDecRespEnc_length c⟩ }

/-- **`DecideResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpDecRespO : PbOwned (pbQpDecRespC (GF := GF)) where
  ownC := qpDecRespOwnC
  ownCFresh := qpDecRespOwnFresh
  anyC := qpDecRespAny

@[simp] theorem pbEncC_pbQpDecRespC (c : QpDecRespC) :
    pbEncC (pbQpDecRespC (GF := GF)) c = qpDecRespEnc c := rfl
@[simp] theorem pbQpDecRespC_ty :
    (pbQpDecRespC (GF := GF)).data.ty = raxos.replica.src.DecideResponse.ty := rfl
@[simp] theorem pbQpDecRespC_roC : (pbQpDecRespC (GF := GF)).data.roC = qpDecRespRoC := rfl
@[simp] theorem pbQpDecRespC_size : (pbQpDecRespC (GF := GF)).data.size = qpDecRespSize := rfl
@[simp] theorem pbQpDecRespC_decC (l : Loc) (c : QpDecRespC) :
    (pbQpDecRespC (GF := GF)).data.decC l c = qpDecRespOwnC l c := rfl
@[simp] theorem pbQpDecRespC_blank (l : Loc) :
    (pbQpDecRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.DecideResponse)) := rfl
theorem pbQpDecRespC_marshals (c : QpDecRespC) :
    (pbQpDecRespC (GF := GF)).data.marshals ((pbQpDecRespC (GF := GF)).data.modelOf c) ↔
      ∀ k ∈ c.batches, models_lab.pbcodec.utf8Valid k.id = true ∧
        ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true := .rfl
theorem pbQpDecRespC_ufValid (c : QpDecRespC) :
    (pbQpDecRespC (GF := GF)).data.ufValid c ↔ qpDecRespUfValid c := qpDecRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen elements is an owned `DecideResponse`** (`ownC`'s intro law, as
`leaseLeasesRespOwnC_intro`): the elements of its `ClientBatches` frozen first. -/
theorem qpDecRespOwnC_intro (l : Loc) (v : raxos.replica.src.DecideResponse)
    (ps : List Loc) (ks : List QpDrBatchC) (ds du : DFrac) (uf : List w8) (hu : ufWire qpDecRespSchema uf) :
    l ↦ v ∗ v.ClientBatches' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpDrBatchRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      qpDecRespOwnC (GF := GF) l ⟨ks, uf⟩ := by
  iintro ⟨Hl, Hps, Hks, Hu⟩
  unfold qpDecRespOwnC qpDecRespOwnP
  iexists v.sizeCache', v.ClientBatches', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end QpxPb
end EtcdGrove
end Perennial

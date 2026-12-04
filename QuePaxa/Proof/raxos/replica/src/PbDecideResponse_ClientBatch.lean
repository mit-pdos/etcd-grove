/-
**`raxos.replica.src.DecideResponse_ClientBatch` as a protobuf message type at its wire content** (#37 S4
QuePaxa, 2026-12-04, pb37-h-qpx; `PbDecisions.lean` with an `int64` `Sender` and a `string` `Id` beside its
repeated field, the elements `SingleMessage`s): the elements of `Messages` are always **frozen**
(`qpDrSingleRoC`), in the frozen message and in the owned one alike; the decoder and `Clone` freeze the elements
they build. A content **marshals** iff its `Id` and every element's string are valid UTF-8. Carrier, witness,
owned and decoded objects as `Decisions`', the scalars beside the slice.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatchWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch_SingleMessage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.DecideResponse_ClientBatch :=
  ⟨raxos.replica.src.DecideResponse_ClientBatch.ty⟩

theorem pbSchemaOf_qpDrSingle [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `DecideResponse_ClientBatch_SingleMessage` element (as `PbLeaseLeasesResponse.lean`'s `leaseStatusFz`) -/

/-- **A `DecideResponse_ClientBatch_SingleMessage`'s frozen fields and unknown fields** (its frozen object without the
hidden-field invariant: timeless, what the parent's carrier holds). -/
def qpDrSingleFz (p : Loc) (k : QpDrSingleC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpDrSingleCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.DecideResponse_ClientBatch_SingleMessage, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem qpDrSingleRoC_fz (p : Loc) (k : QpDrSingleC) : qpDrSingleRoC (GF := GF) p k ⊢ qpDrSingleFz p k := by
  unfold qpDrSingleRoC qpDrSingleFz pbMsg
  iintro ⟨%Hp, #Hc, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexact Hc
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
/-- **A decoded `DecideResponse_ClientBatch_SingleMessage`, frozen** (its unknown fields valid). -/
theorem qpDrSingleDecSt_freeze (l : Loc) (c : QpDrSingleC) (hu : ufWire qpDrSingleSchema c.uf) (E : CoPset) :
    qpDrSingleDecSt (GF := GF) l c ⊢ |={E}=> qpDrSingleRoC l c := by
  unfold qpDrSingleDecSt qpDrSingleRoC qpDrSingleCells qpDrSingleFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1⟩
  simp only at Hv ⊢
  subst Hv
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Message with #H1
  imod pbMsg_alloc raxos.replica.src.DecideResponse_ClientBatch_SingleMessage l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty) c.uf
        rw [pbSchemaOf_qpDrSingle]; exact qpUfWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact H1
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `DecideResponse_ClientBatch_SingleMessage`s (as `LeaseLeasesResponse`'s lists of `LeaseStatus`es) -/

instance qpDrSingleFz_persistent (p : Loc) (k : QpDrSingleC) : Persistent (qpDrSingleFz (GF := GF) p k) := by
  unfold qpDrSingleFz; infer_instance

instance qpDrSingleFz_timeless (p : Loc) (k : QpDrSingleC) : Timeless (qpDrSingleFz (GF := GF) p k) := by
  unfold qpDrSingleFz qpDrSingleCells qpDrSingleFields; infer_instance

open Iris.ProofMode in
theorem qpDrSingleFz_agree (p : Loc) (k1 k2 : QpDrSingleC) : qpDrSingleFz (GF := GF) p k1 ⊢ qpDrSingleFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold qpDrSingleFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := qpDrSingleCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  rcases k1 with ⟨_, _⟩
  rcases k2 with ⟨_, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem qpDrSinglesFz_agree (ps : List Loc) : ∀ ks1 ks2 : List QpDrSingleC,
    ([∗list] p;k ∈ ps;ks1, qpDrSingleFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, qpDrSingleFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := qpDrSingleFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem qpDrSinglesRoC_fz (ps : List Loc) (ks : List QpDrSingleC) :
    ([∗list] p;k ∈ ps;ks, qpDrSingleRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, qpDrSingleFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact qpDrSingleRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem qpDrSinglesRoC_valid (ps : List Loc) : ∀ ks : List QpDrSingleC,
    ([∗list] p;k ∈ ps;ks, qpDrSingleRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire qpDrSingleSchema k.uf⌝ := by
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
    iunfold qpDrSingleRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `qpDrSingleDecSt_freeze`). -/
theorem qpDrSinglesDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List QpDrSingleC, (∀ k ∈ ks, ufWire qpDrSingleSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, qpDrSingleDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, qpDrSingleRoC p k := by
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
    imod (qpDrSingleDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible field frozen, with its elements' frozen fields** (the carrier). -/
def qpDrBatchCells (l : Loc) (c : QpDrBatchC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Id"] ↦□ c.id ∗
    l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Messages"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.msgs, qpDrSingleFz p k)

/-- **The level's visible field frozen, with its frozen elements.** -/
def qpDrBatchSubs (l : Loc) (c : QpDrBatchC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Id"] ↦□ c.id ∗
    l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Messages"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.msgs, qpDrSingleRoC p k)

instance qpDrBatchCells_persistent (l : Loc) (c : QpDrBatchC) :
    Persistent (qpDrBatchCells (GF := GF) l c) := by
  unfold qpDrBatchCells; infer_instance

instance qpDrBatchSubs_persistent (l : Loc) (c : QpDrBatchC) :
    Persistent (qpDrBatchSubs (GF := GF) l c) := by
  unfold qpDrBatchSubs; infer_instance

instance qpDrBatchCells_timeless (l : Loc) (c : QpDrBatchC) :
    Timeless (qpDrBatchCells (GF := GF) l c) := by
  unfold qpDrBatchCells; infer_instance

open Iris.ProofMode in
theorem qpDrBatchCells_agree (l : Loc) (c1 c2 : QpDrBatchC) :
    qpDrBatchCells (GF := GF) l c1 ⊢ qpDrBatchCells l c2 -∗
      ⌜c1.sender = c2.sender ∧ c1.id = c2.id ∧ c1.msgs = c2.msgs⌝ := by
  unfold qpDrBatchCells
  iintro ⟨%ss, %ps, H1, H2, H3, H4, Hk⟩ ⟨%ss', %ps', H1', H2', H3', H4', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a2 := qpDrSinglesFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨e1, e2, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_qpDrBatch [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.DecideResponse_ClientBatch where
  cells l uf n := iprop(∃ c : QpDrBatchC, qpDrBatchCells l c ∗ ⌜c.uf = uf ∧ qpDrBatchSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpDrBatchCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold qpDrBatchSize
    rw [Ha.1, Ha.2.1, Ha.2.2, h1.1, h2.1]

theorem pbCells_qpDrBatch [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.DecideResponse_ClientBatch l uf n =
      iprop(∃ c : QpDrBatchC, qpDrBatchCells l c ∗ ⌜c.uf = uf ∧ qpDrBatchSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DecideResponse_ClientBatch` holding exactly `c`.** -/
def qpDrBatchRoC (l : Loc) (c : QpDrBatchC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpDrBatchSubs l c ∗ pbMsg raxos.replica.src.DecideResponse_ClientBatch l c.uf ∗
    ⌜ufWire qpDrBatchSchema c.uf⌝)

instance qpDrBatchRoC_persistent (l : Loc) (c : QpDrBatchC) :
    Persistent (qpDrBatchRoC (GF := GF) l c) := by
  unfold qpDrBatchRoC; infer_instance

/-- The elements' size caches fresh, for good. -/
def qpDrBatchSubFresh (ps : List Loc) (c : QpDrBatchC) : IProp GF :=
  iprop([∗list] p;k ∈ ps;c.msgs, qpDrSingleFresh p k)

instance qpDrBatchSubFresh_persistent (ps : List Loc) (c : QpDrBatchC) :
    Persistent (qpDrBatchSubFresh (GF := GF) ps c) := by
  unfold qpDrBatchSubFresh; infer_instance

/-- **The size caches of the frozen message and its elements fresh, for good** (`pbQpDrBatchC`'s `PbCodecOk`
witness). -/
def qpDrBatchFresh (l : Loc) (c : QpDrBatchC) : IProp GF :=
  iprop(pbFresh raxos.replica.src.DecideResponse_ClientBatch l c.uf (qpDrBatchSize c) ∗
    ∃ (ss : GoSlice) (ps : List Loc), l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Messages"] ↦□ ss ∗
      ss ↦*□ ps ∗ qpDrBatchSubFresh ps c)

instance qpDrBatchFresh_persistent (l : Loc) (c : QpDrBatchC) :
    Persistent (qpDrBatchFresh (GF := GF) l c) := by
  unfold qpDrBatchFresh; infer_instance

open Iris.ProofMode in
theorem qpDrBatchRoC_cells (l : Loc) (c : QpDrBatchC) :
    qpDrBatchRoC (GF := GF) l c ⊢
      pbCells raxos.replica.src.DecideResponse_ClientBatch l c.uf (qpDrBatchSize c) := by
  rw [pbCells_qpDrBatch]
  unfold qpDrBatchRoC qpDrBatchSubs
  iintro ⟨-, ⟨%ss, %ps, #H1, #H2, #H3, #H4, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold qpDrBatchCells
    iexists ss, ps
    iframe H1 H2 H3 H4
    iapply qpDrSinglesRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*DecideResponse_ClientBatch` holding `c`**, its cache `sc`, its slice `ss` of frozen elements `ps`. -/
def qpDrBatchOwnP (l : Loc) (c : QpDrBatchC) (sc : w32) (ss : GoSlice) (ps : List Loc) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideResponse_ClientBatch, l ↦ v ∗
    ⌜v.Sender' = c.sender ∧ v.Id' = c.id ∧ v.Messages' = ss ∧ v.sizeCache' = sc ∧
      ufWire qpDrBatchSchema c.uf⌝ ∗
    (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.msgs, qpDrSingleRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*DecideResponse_ClientBatch` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def qpDrBatchOwnC (l : Loc) (c : QpDrBatchC) : IProp GF :=
  iprop(∃ (sc : w32) (ss : GoSlice) (ps : List Loc), qpDrBatchOwnP l c sc ss ps)

/-- An owned `*DecideResponse_ClientBatch` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def qpDrBatchOwnFresh (l : Loc) (c : QpDrBatchC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
      qpDrBatchOwnP l c (cacheStore (qpDrBatchSize c)) ss ps ∗ qpDrBatchSubFresh ps c)

/-- Any owned `*DecideResponse_ClientBatch`. -/
def qpDrBatchAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.DecideResponse_ClientBatch, l ↦ v)

/-- **A `*DecideResponse_ClientBatch` at `l` holding `c` while it is decoded or merged into**, its elements and its slice
owned. -/
def qpDrBatchDecSt (l : Loc) (c : QpDrBatchC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.DecideResponse_ClientBatch,
    l ↦ v ∗ ⌜v.Sender' = c.sender ∧ v.Id' = c.id⌝ ∗
    (∃ ps : List Loc, v.Messages' ↦* ps ∗ ownSliceCap Loc v.Messages' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.msgs, qpDrSingleDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its elements frozen**: the owned object. -/
theorem qpDrBatchDecSt_freeze (l : Loc) (c : QpDrBatchC) (hu : qpDrBatchUfValid c) (E : CoPset) :
    qpDrBatchDecSt (GF := GF) l c ⊢ |={E}=> qpDrBatchOwnC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpDrBatchDecSt qpDrBatchOwnC qpDrBatchOwnP
  iintro ⟨%v, Hl, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpDrSinglesDec_freeze ps E c.msgs hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Messages', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨Hd.1, Hd.2, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem qpDrBatchDecSt_any (l : Loc) (c : QpDrBatchC) :
    qpDrBatchDecSt (GF := GF) l c ⊢ qpDrBatchAny l := by
  unfold qpDrBatchDecSt qpDrBatchAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-zero `Sender` and a non-empty `Id` copied, each element
of `src`'s `Messages` cloned and appended, `src`'s unknown fields appended. -/
def qpDrBatchMergeC (c src : QpDrBatchC) : QpDrBatchC :=
  ⟨if src.sender = 0 then c.sender else src.sender, c.msgs ++ src.msgs,
   if src.id = [] then c.id else src.id, c.uf ++ src.uf⟩

theorem qpDrBatchMergeC_empty (src : QpDrBatchC) : qpDrBatchMergeC qpDrBatchEmpty src = src := by
  rcases src with ⟨x, ks, e, u⟩
  simp only [qpDrBatchMergeC, qpDrBatchEmpty, List.nil_append, qpIte0, qpIteNil]

/-- **The store of a `DecideResponse_ClientBatch`** (`Store.lean`): each element a pointer to its store (`nil` if none). The
unknown fields are not stored. -/
def qpDrBatchTree (m : QpDrBatchC) : VTree :=
  .strct raxos.replica.src.DecideResponse_ClientBatch.ty
    [(go!"Sender", go.int64),
     (go!"Messages", go.GoType.SliceType (go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty)),
     (go!"Id", go.string)]
    [.leaf #m.sender, sliceTree (go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty)
      (m.msgs.map fun k => .ptr raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty (qpDrSingleTree k)),
     .leaf #m.id]

/-- The levels of a `DecideResponse_ClientBatch`: its own, each element's. -/
def qpDrBatchLevels (c : QpDrBatchC) : List (FieldSchema × List w8) :=
  (qpDrBatchSchema, c.uf) :: c.msgs.map fun k => (qpDrSingleSchema, k.uf)

theorem qpDrBatchLevels_valid (c : QpDrBatchC) :
    (∀ p ∈ qpDrBatchLevels c, ufWire p.1 p.2) ↔ qpDrBatchUfValid c := by
  rcases c with ⟨x, ks, e, u⟩; simp [qpDrBatchLevels, qpDrBatchUfValid, qpDrSingleUfValid]

open Iris.ProofMode in
theorem qpDrBatchRoC_valid (l : Loc) (c : QpDrBatchC) :
    qpDrBatchRoC (GF := GF) l c ⊢ ⌜qpDrBatchUfValid c⌝ := by
  unfold qpDrBatchRoC qpDrBatchSubs
  iintro ⟨-, ⟨%ss, %ps, -, -, -, -, Hk⟩, -, %Hu⟩
  ihave %H2 := qpDrSinglesRoC_valid ps c.msgs $$ Hk
  ipureintro; exact ⟨Hu, H2⟩

open Iris.ProofMode in
/-- **`DecideResponse_ClientBatch` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpDrBatchM : PbModelC GF where
  ty := raxos.replica.src.DecideResponse_ClientBatch.ty
  M := QpDrBatchC
  ro l m := iprop(∃ c, qpDrBatchRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.id = true ∧ ∀ k ∈ m.msgs, models_lab.pbcodec.utf8Valid k.name = true
  wire m bs := qpDrBatchDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.DecideResponse_ClientBatch))
  dec l m := iprop(∃ c, qpDrBatchOwnC l c ∗ ⌜id c = m⌝)
  C := QpDrBatchC
  roC := qpDrBatchRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := qpDrBatchLevels
  size := qpDrBatchSize
  tree := qpDrBatchTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := qpDrBatchRoC_valid l c $$ H
    ipureintro
    exact (qpDrBatchLevels_valid c).2 Hu
  decC := qpDrBatchOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DecideResponse_ClientBatch`'s encoder**: `qpDrBatchEnc`, its `enc_ok` the round trip (a theorem). -/
def pbQpDrBatchC : PbTypeC GF where
  data := pbQpDrBatchM
  encd := { enc := qpDrBatchEnc
            enc_ok := fun c hm hu hs =>
              ⟨qpDrBatchDecodeC_enc c ((qpDrBatchLevels_valid c).1 hu) hm.2 hm.1 hs, qpDrBatchEnc_length c⟩ }

/-- **`DecideResponse_ClientBatch`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpDrBatchO : PbOwned (pbQpDrBatchC (GF := GF)) where
  ownC := qpDrBatchOwnC
  ownCFresh := qpDrBatchOwnFresh
  anyC := qpDrBatchAny

@[simp] theorem pbEncC_pbQpDrBatchC (c : QpDrBatchC) :
    pbEncC (pbQpDrBatchC (GF := GF)) c = qpDrBatchEnc c := rfl
@[simp] theorem pbQpDrBatchC_ty :
    (pbQpDrBatchC (GF := GF)).data.ty = raxos.replica.src.DecideResponse_ClientBatch.ty := rfl
@[simp] theorem pbQpDrBatchC_roC : (pbQpDrBatchC (GF := GF)).data.roC = qpDrBatchRoC := rfl
@[simp] theorem pbQpDrBatchC_size : (pbQpDrBatchC (GF := GF)).data.size = qpDrBatchSize := rfl
@[simp] theorem pbQpDrBatchC_decC (l : Loc) (c : QpDrBatchC) :
    (pbQpDrBatchC (GF := GF)).data.decC l c = qpDrBatchOwnC l c := rfl
@[simp] theorem pbQpDrBatchC_blank (l : Loc) :
    (pbQpDrBatchC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.DecideResponse_ClientBatch)) := rfl
theorem pbQpDrBatchC_marshals (c : QpDrBatchC) :
    (pbQpDrBatchC (GF := GF)).data.marshals ((pbQpDrBatchC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.id = true ∧ ∀ k ∈ c.msgs, models_lab.pbcodec.utf8Valid k.name = true := .rfl
theorem pbQpDrBatchC_ufValid (c : QpDrBatchC) :
    (pbQpDrBatchC (GF := GF)).data.ufValid c ↔ qpDrBatchUfValid c := qpDrBatchLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen elements is an owned `DecideResponse_ClientBatch`** (`ownC`'s intro law, as
`leaseLeasesRespOwnC_intro`): the elements of its `Messages` frozen first. -/
theorem qpDrBatchOwnC_intro (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch)
    (ps : List Loc) (ks : List QpDrSingleC) (ds du : DFrac) (uf : List w8) (hu : ufWire qpDrBatchSchema uf) :
    l ↦ v ∗ v.Messages' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpDrSingleRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      qpDrBatchOwnC (GF := GF) l ⟨v.Sender', ks, v.Id', uf⟩ := by
  iintro ⟨Hl, Hps, Hks, Hu⟩
  unfold qpDrBatchOwnC qpDrBatchOwnP
  iexists v.sizeCache', v.Messages', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end QpxPb
end EtcdGrove
end Perennial

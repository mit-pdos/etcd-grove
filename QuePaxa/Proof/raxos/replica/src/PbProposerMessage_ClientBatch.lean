/-
**`raxos.replica.src.ProposerMessage_ClientBatch` as a protobuf message type at its wire content** (#37 S4
QuePaxa, 2026-12-04, pb37-h-qpx; `PbDecisions.lean` with an `int64` `Sender` and a `string` `Id` beside its
repeated field, the elements `SingleMessage`s): the elements of `Messages` are always **frozen**
(`qpPmSingleRoC`), in the frozen message and in the owned one alike; the decoder and `Clone` freeze the elements
they build. A content **marshals** iff its `Id` and every element's string are valid UTF-8. Carrier, witness,
owned and decoded objects as `Decisions`', the scalars beside the slice.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatchWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.ProposerMessage_ClientBatch :=
  ⟨raxos.replica.src.ProposerMessage_ClientBatch.ty⟩

theorem pbSchemaOf_qpPmSingle [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `ProposerMessage_ClientBatch_SingleMessage` element (as `PbLeaseLeasesResponse.lean`'s `leaseStatusFz`) -/

/-- **A `ProposerMessage_ClientBatch_SingleMessage`'s frozen fields and unknown fields** (its frozen object without the
hidden-field invariant: timeless, what the parent's carrier holds). -/
def qpPmSingleFz (p : Loc) (k : QpPmSingleC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpPmSingleCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem qpPmSingleRoC_fz (p : Loc) (k : QpPmSingleC) : qpPmSingleRoC (GF := GF) p k ⊢ qpPmSingleFz p k := by
  unfold qpPmSingleRoC qpPmSingleFz pbMsg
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
/-- **A decoded `ProposerMessage_ClientBatch_SingleMessage`, frozen** (its unknown fields valid). -/
theorem qpPmSingleDecSt_freeze (l : Loc) (c : QpPmSingleC) (hu : ufWire qpPmSingleSchema c.uf) (E : CoPset) :
    qpPmSingleDecSt (GF := GF) l c ⊢ |={E}=> qpPmSingleRoC l c := by
  unfold qpPmSingleDecSt qpPmSingleRoC qpPmSingleCells qpPmSingleFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1⟩
  simp only at Hv ⊢
  subst Hv
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Message with #H1
  imod pbMsg_alloc raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty) c.uf
        rw [pbSchemaOf_qpPmSingle]; exact qpUfWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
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

/-! ### Lists of `ProposerMessage_ClientBatch_SingleMessage`s (as `LeaseLeasesResponse`'s lists of `LeaseStatus`es) -/

instance qpPmSingleFz_persistent (p : Loc) (k : QpPmSingleC) : Persistent (qpPmSingleFz (GF := GF) p k) := by
  unfold qpPmSingleFz; infer_instance

instance qpPmSingleFz_timeless (p : Loc) (k : QpPmSingleC) : Timeless (qpPmSingleFz (GF := GF) p k) := by
  unfold qpPmSingleFz qpPmSingleCells qpPmSingleFields; infer_instance

open Iris.ProofMode in
theorem qpPmSingleFz_agree (p : Loc) (k1 k2 : QpPmSingleC) : qpPmSingleFz (GF := GF) p k1 ⊢ qpPmSingleFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold qpPmSingleFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := qpPmSingleCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  rcases k1 with ⟨_, _⟩
  rcases k2 with ⟨_, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem qpPmSinglesFz_agree (ps : List Loc) : ∀ ks1 ks2 : List QpPmSingleC,
    ([∗list] p;k ∈ ps;ks1, qpPmSingleFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, qpPmSingleFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := qpPmSingleFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem qpPmSinglesRoC_fz (ps : List Loc) (ks : List QpPmSingleC) :
    ([∗list] p;k ∈ ps;ks, qpPmSingleRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, qpPmSingleFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact qpPmSingleRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem qpPmSinglesRoC_valid (ps : List Loc) : ∀ ks : List QpPmSingleC,
    ([∗list] p;k ∈ ps;ks, qpPmSingleRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire qpPmSingleSchema k.uf⌝ := by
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
    iunfold qpPmSingleRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `qpPmSingleDecSt_freeze`). -/
theorem qpPmSinglesDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List QpPmSingleC, (∀ k ∈ ks, ufWire qpPmSingleSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, qpPmSingleDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, qpPmSingleRoC p k := by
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
    imod (qpPmSingleDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible field frozen, with its elements' frozen fields** (the carrier). -/
def qpPmBatchCells (l : Loc) (c : QpPmBatchC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦□ c.id ∗
    l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.msgs, qpPmSingleFz p k)

/-- **The level's visible field frozen, with its frozen elements.** -/
def qpPmBatchSubs (l : Loc) (c : QpPmBatchC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦□ c.id ∗
    l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.msgs, qpPmSingleRoC p k)

instance qpPmBatchCells_persistent (l : Loc) (c : QpPmBatchC) :
    Persistent (qpPmBatchCells (GF := GF) l c) := by
  unfold qpPmBatchCells; infer_instance

instance qpPmBatchSubs_persistent (l : Loc) (c : QpPmBatchC) :
    Persistent (qpPmBatchSubs (GF := GF) l c) := by
  unfold qpPmBatchSubs; infer_instance

instance qpPmBatchCells_timeless (l : Loc) (c : QpPmBatchC) :
    Timeless (qpPmBatchCells (GF := GF) l c) := by
  unfold qpPmBatchCells; infer_instance

open Iris.ProofMode in
theorem qpPmBatchCells_agree (l : Loc) (c1 c2 : QpPmBatchC) :
    qpPmBatchCells (GF := GF) l c1 ⊢ qpPmBatchCells l c2 -∗
      ⌜c1.sender = c2.sender ∧ c1.id = c2.id ∧ c1.msgs = c2.msgs⌝ := by
  unfold qpPmBatchCells
  iintro ⟨%ss, %ps, H1, H2, H3, H4, Hk⟩ ⟨%ss', %ps', H1', H2', H3', H4', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a2 := qpPmSinglesFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨e1, e2, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_qpPmBatch [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.ProposerMessage_ClientBatch where
  cells l uf n := iprop(∃ c : QpPmBatchC, qpPmBatchCells l c ∗ ⌜c.uf = uf ∧ qpPmBatchSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpPmBatchCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold qpPmBatchSize
    rw [Ha.1, Ha.2.1, Ha.2.2, h1.1, h2.1]

theorem pbCells_qpPmBatch [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.ProposerMessage_ClientBatch l uf n =
      iprop(∃ c : QpPmBatchC, qpPmBatchCells l c ∗ ⌜c.uf = uf ∧ qpPmBatchSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*ProposerMessage_ClientBatch` holding exactly `c`.** -/
def qpPmBatchRoC (l : Loc) (c : QpPmBatchC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpPmBatchSubs l c ∗ pbMsg raxos.replica.src.ProposerMessage_ClientBatch l c.uf ∗
    ⌜ufWire qpPmBatchSchema c.uf⌝)

instance qpPmBatchRoC_persistent (l : Loc) (c : QpPmBatchC) :
    Persistent (qpPmBatchRoC (GF := GF) l c) := by
  unfold qpPmBatchRoC; infer_instance

/-- The elements' size caches fresh, for good. -/
def qpPmBatchSubFresh (ps : List Loc) (c : QpPmBatchC) : IProp GF :=
  iprop([∗list] p;k ∈ ps;c.msgs, qpPmSingleFresh p k)

instance qpPmBatchSubFresh_persistent (ps : List Loc) (c : QpPmBatchC) :
    Persistent (qpPmBatchSubFresh (GF := GF) ps c) := by
  unfold qpPmBatchSubFresh; infer_instance

/-- **The size caches of the frozen message and its elements fresh, for good** (`pbQpPmBatchC`'s `PbCodecOk`
witness). -/
def qpPmBatchFresh (l : Loc) (c : QpPmBatchC) : IProp GF :=
  iprop(pbFresh raxos.replica.src.ProposerMessage_ClientBatch l c.uf (qpPmBatchSize c) ∗
    ∃ (ss : GoSlice) (ps : List Loc), l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦□ ss ∗
      ss ↦*□ ps ∗ qpPmBatchSubFresh ps c)

instance qpPmBatchFresh_persistent (l : Loc) (c : QpPmBatchC) :
    Persistent (qpPmBatchFresh (GF := GF) l c) := by
  unfold qpPmBatchFresh; infer_instance

open Iris.ProofMode in
theorem qpPmBatchRoC_cells (l : Loc) (c : QpPmBatchC) :
    qpPmBatchRoC (GF := GF) l c ⊢
      pbCells raxos.replica.src.ProposerMessage_ClientBatch l c.uf (qpPmBatchSize c) := by
  rw [pbCells_qpPmBatch]
  unfold qpPmBatchRoC qpPmBatchSubs
  iintro ⟨-, ⟨%ss, %ps, #H1, #H2, #H3, #H4, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold qpPmBatchCells
    iexists ss, ps
    iframe H1 H2 H3 H4
    iapply qpPmSinglesRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*ProposerMessage_ClientBatch` holding `c`**, its cache `sc`, its slice `ss` of frozen elements `ps`. -/
def qpPmBatchOwnP (l : Loc) (c : QpPmBatchC) (sc : w32) (ss : GoSlice) (ps : List Loc) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_ClientBatch, l ↦ v ∗
    ⌜v.Sender' = c.sender ∧ v.Id' = c.id ∧ v.Messages' = ss ∧ v.sizeCache' = sc ∧
      ufWire qpPmBatchSchema c.uf⌝ ∗
    (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.msgs, qpPmSingleRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*ProposerMessage_ClientBatch` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def qpPmBatchOwnC (l : Loc) (c : QpPmBatchC) : IProp GF :=
  iprop(∃ (sc : w32) (ss : GoSlice) (ps : List Loc), qpPmBatchOwnP l c sc ss ps)

/-- An owned `*ProposerMessage_ClientBatch` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def qpPmBatchOwnFresh (l : Loc) (c : QpPmBatchC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
      qpPmBatchOwnP l c (cacheStore (qpPmBatchSize c)) ss ps ∗ qpPmBatchSubFresh ps c)

/-- Any owned `*ProposerMessage_ClientBatch`. -/
def qpPmBatchAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.ProposerMessage_ClientBatch, l ↦ v)

/-- **A `*ProposerMessage_ClientBatch` at `l` holding `c` while it is decoded or merged into**, its elements and its slice
owned. -/
def qpPmBatchDecSt (l : Loc) (c : QpPmBatchC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_ClientBatch,
    l ↦ v ∗ ⌜v.Sender' = c.sender ∧ v.Id' = c.id⌝ ∗
    (∃ ps : List Loc, v.Messages' ↦* ps ∗ ownSliceCap Loc v.Messages' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.msgs, qpPmSingleDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its elements frozen**: the owned object. -/
theorem qpPmBatchDecSt_freeze (l : Loc) (c : QpPmBatchC) (hu : qpPmBatchUfValid c) (E : CoPset) :
    qpPmBatchDecSt (GF := GF) l c ⊢ |={E}=> qpPmBatchOwnC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpPmBatchDecSt qpPmBatchOwnC qpPmBatchOwnP
  iintro ⟨%v, Hl, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpPmSinglesDec_freeze ps E c.msgs hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Messages', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨Hd.1, Hd.2, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem qpPmBatchDecSt_any (l : Loc) (c : QpPmBatchC) :
    qpPmBatchDecSt (GF := GF) l c ⊢ qpPmBatchAny l := by
  unfold qpPmBatchDecSt qpPmBatchAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-zero `Sender` and a non-empty `Id` copied, each element
of `src`'s `Messages` cloned and appended, `src`'s unknown fields appended. -/
def qpPmBatchMergeC (c src : QpPmBatchC) : QpPmBatchC :=
  ⟨if src.sender = 0 then c.sender else src.sender, c.msgs ++ src.msgs,
   if src.id = [] then c.id else src.id, c.uf ++ src.uf⟩

theorem qpPmBatchMergeC_empty (src : QpPmBatchC) : qpPmBatchMergeC qpPmBatchEmpty src = src := by
  rcases src with ⟨x, ks, e, u⟩
  simp only [qpPmBatchMergeC, qpPmBatchEmpty, List.nil_append, qpIte0, qpIteNil]

/-- **The store of a `ProposerMessage_ClientBatch`** (`Store.lean`): each element a pointer to its store (`nil` if none). The
unknown fields are not stored. -/
def qpPmBatchTree (m : QpPmBatchC) : VTree :=
  .strct raxos.replica.src.ProposerMessage_ClientBatch.ty
    [(go!"Sender", go.int64),
     (go!"Messages", go.GoType.SliceType (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty)),
     (go!"Id", go.string)]
    [.leaf #m.sender, sliceTree (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty)
      (m.msgs.map fun k => .ptr raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty (qpPmSingleTree k)),
     .leaf #m.id]

/-- The levels of a `ProposerMessage_ClientBatch`: its own, each element's. -/
def qpPmBatchLevels (c : QpPmBatchC) : List (FieldSchema × List w8) :=
  (qpPmBatchSchema, c.uf) :: c.msgs.map fun k => (qpPmSingleSchema, k.uf)

theorem qpPmBatchLevels_valid (c : QpPmBatchC) :
    (∀ p ∈ qpPmBatchLevels c, ufWire p.1 p.2) ↔ qpPmBatchUfValid c := by
  rcases c with ⟨x, ks, e, u⟩; simp [qpPmBatchLevels, qpPmBatchUfValid, qpPmSingleUfValid]

open Iris.ProofMode in
theorem qpPmBatchRoC_valid (l : Loc) (c : QpPmBatchC) :
    qpPmBatchRoC (GF := GF) l c ⊢ ⌜qpPmBatchUfValid c⌝ := by
  unfold qpPmBatchRoC qpPmBatchSubs
  iintro ⟨-, ⟨%ss, %ps, -, -, -, -, Hk⟩, -, %Hu⟩
  ihave %H2 := qpPmSinglesRoC_valid ps c.msgs $$ Hk
  ipureintro; exact ⟨Hu, H2⟩

open Iris.ProofMode in
/-- **`ProposerMessage_ClientBatch` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpPmBatchM : PbModelC GF where
  ty := raxos.replica.src.ProposerMessage_ClientBatch.ty
  M := QpPmBatchC
  ro l m := iprop(∃ c, qpPmBatchRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.id = true ∧ ∀ k ∈ m.msgs, models_lab.pbcodec.utf8Valid k.name = true
  wire m bs := qpPmBatchDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_ClientBatch))
  dec l m := iprop(∃ c, qpPmBatchOwnC l c ∗ ⌜id c = m⌝)
  C := QpPmBatchC
  roC := qpPmBatchRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := qpPmBatchLevels
  size := qpPmBatchSize
  tree := qpPmBatchTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := qpPmBatchRoC_valid l c $$ H
    ipureintro
    exact (qpPmBatchLevels_valid c).2 Hu
  decC := qpPmBatchOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ProposerMessage_ClientBatch`'s encoder**: `qpPmBatchEnc`, its `enc_ok` the round trip (a theorem). -/
def pbQpPmBatchC : PbTypeC GF where
  data := pbQpPmBatchM
  encd := { enc := qpPmBatchEnc
            enc_ok := fun c hm hu hs =>
              ⟨qpPmBatchDecodeC_enc c ((qpPmBatchLevels_valid c).1 hu) hm.2 hm.1 hs, qpPmBatchEnc_length c⟩ }

/-- **`ProposerMessage_ClientBatch`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpPmBatchO : PbOwned (pbQpPmBatchC (GF := GF)) where
  ownC := qpPmBatchOwnC
  ownCFresh := qpPmBatchOwnFresh
  anyC := qpPmBatchAny

@[simp] theorem pbEncC_pbQpPmBatchC (c : QpPmBatchC) :
    pbEncC (pbQpPmBatchC (GF := GF)) c = qpPmBatchEnc c := rfl
@[simp] theorem pbQpPmBatchC_ty :
    (pbQpPmBatchC (GF := GF)).data.ty = raxos.replica.src.ProposerMessage_ClientBatch.ty := rfl
@[simp] theorem pbQpPmBatchC_roC : (pbQpPmBatchC (GF := GF)).data.roC = qpPmBatchRoC := rfl
@[simp] theorem pbQpPmBatchC_size : (pbQpPmBatchC (GF := GF)).data.size = qpPmBatchSize := rfl
@[simp] theorem pbQpPmBatchC_decC (l : Loc) (c : QpPmBatchC) :
    (pbQpPmBatchC (GF := GF)).data.decC l c = qpPmBatchOwnC l c := rfl
@[simp] theorem pbQpPmBatchC_blank (l : Loc) :
    (pbQpPmBatchC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_ClientBatch)) := rfl
theorem pbQpPmBatchC_marshals (c : QpPmBatchC) :
    (pbQpPmBatchC (GF := GF)).data.marshals ((pbQpPmBatchC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.id = true ∧ ∀ k ∈ c.msgs, models_lab.pbcodec.utf8Valid k.name = true := .rfl
theorem pbQpPmBatchC_ufValid (c : QpPmBatchC) :
    (pbQpPmBatchC (GF := GF)).data.ufValid c ↔ qpPmBatchUfValid c := qpPmBatchLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen elements is an owned `ProposerMessage_ClientBatch`** (`ownC`'s intro law, as
`leaseLeasesRespOwnC_intro`): the elements of its `Messages` frozen first. -/
theorem qpPmBatchOwnC_intro (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch)
    (ps : List Loc) (ks : List QpPmSingleC) (ds du : DFrac) (uf : List w8) (hu : ufWire qpPmBatchSchema uf) :
    l ↦ v ∗ v.Messages' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpPmSingleRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      qpPmBatchOwnC (GF := GF) l ⟨v.Sender', ks, v.Id', uf⟩ := by
  iintro ⟨Hl, Hps, Hks, Hu⟩
  unfold qpPmBatchOwnC qpPmBatchOwnP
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

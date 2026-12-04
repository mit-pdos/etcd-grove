/-
**`etcdserverpb.LeaseLeasesResponse` as a protobuf message type at its wire content** (#37 S4.3 batch D, 2026-12-03;
by the S4.1 recipe: `PbDeleteRangeResponse.lean` without its varint, the elements `LeaseStatus`es): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Leases` (`etcdserverpb.LeaseStatus`) are always
**frozen** (`hdrRoC`, `leaseStatusRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out.

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Leases`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `leaseStatusFz`):
  timeless, and two carriers agree structurally (`leaseStatusesFz_agree`).
- **The witness** `leaseLeasesRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `leaseLeasesRespSubFresh`).
- **Owned** (`leaseLeasesRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`leaseLeasesRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `leaseStatusDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatus

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseLeasesResponse :=
  ⟨etcdserverpb.LeaseLeasesResponse.ty⟩

theorem pbSchemaOf_leaseStatus [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseStatus.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseStatus.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_leaseLeasesResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseLeasesResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseLeasesResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `LeaseStatus` element (as `PbPutResponse.lean`'s `kvFz`, `PbKeyValue.lean`'s `kvDecSt_freeze`) -/

/-- **A `LeaseStatus`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def leaseStatusFz (p : Loc) (k : LeaseStatusC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ leaseStatusCells p k ∗
    ∃ us : GoSlice, p.[etcdserverpb.LeaseStatus, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem leaseStatusRoC_fz (p : Loc) (k : LeaseStatusC) : leaseStatusRoC (GF := GF) p k ⊢ leaseStatusFz p k := by
  unfold leaseStatusRoC leaseStatusFz pbMsg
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
/-- **A decoded `LeaseStatus`, frozen** (its unknown fields valid). -/
theorem leaseStatusDecSt_freeze (l : Loc) (c : LeaseStatusC) (hu : ufWire leaseStatusSchema c.uf) (E : CoPset) :
    leaseStatusDecSt (GF := GF) l c ⊢ |={E}=> leaseStatusRoC l c := by
  unfold leaseStatusDecSt leaseStatusRoC leaseStatusCells leaseStatusFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, us, sc⟩
  simp only at Hv ⊢
  subst Hv
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #H1
  imod pbMsg_alloc etcdserverpb.LeaseStatus l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseStatus.ty) c.uf
        rw [pbSchemaOf_leaseStatus]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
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

/-! ### Lists of `LeaseStatus`es (as `DeleteRangeResponse`'s lists of `KeyValue`s) -/

instance leaseStatusFz_persistent (p : Loc) (k : LeaseStatusC) : Persistent (leaseStatusFz (GF := GF) p k) := by
  unfold leaseStatusFz; infer_instance

instance leaseStatusFz_timeless (p : Loc) (k : LeaseStatusC) : Timeless (leaseStatusFz (GF := GF) p k) := by
  unfold leaseStatusFz leaseStatusCells leaseStatusFields; infer_instance

open Iris.ProofMode in
theorem leaseStatusFz_agree (p : Loc) (k1 k2 : LeaseStatusC) : leaseStatusFz (GF := GF) p k1 ⊢ leaseStatusFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold leaseStatusFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := leaseStatusCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  rcases k1 with ⟨_, _⟩
  rcases k2 with ⟨_, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem leaseStatusesFz_agree (ps : List Loc) : ∀ ks1 ks2 : List LeaseStatusC,
    ([∗list] p;k ∈ ps;ks1, leaseStatusFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, leaseStatusFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := leaseStatusFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem leaseStatusesRoC_fz (ps : List Loc) (ks : List LeaseStatusC) :
    ([∗list] p;k ∈ ps;ks, leaseStatusRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, leaseStatusFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact leaseStatusRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem leaseStatusesRoC_valid (ps : List Loc) : ∀ ks : List LeaseStatusC,
    ([∗list] p;k ∈ ps;ks, leaseStatusRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire leaseStatusSchema k.uf⌝ := by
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
    iunfold leaseStatusRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `leaseStatusDecSt_freeze`). -/
theorem leaseStatusesDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List LeaseStatusC, (∀ k ∈ ks, ufWire leaseStatusSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, leaseStatusDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, leaseStatusRoC p k := by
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
    imod (leaseStatusDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def leaseLeasesRespCells (l : Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.LeaseLeasesResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseLeasesResponse, go!"Leases"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.leases, leaseStatusFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def leaseLeasesRespSubs (l : Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.LeaseLeasesResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseLeasesResponse, go!"Leases"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.leases, leaseStatusRoC p k)

instance leaseLeasesRespCells_persistent (l : Loc) (c : LeaseLeasesRespC) :
    Persistent (leaseLeasesRespCells (GF := GF) l c) := by
  unfold leaseLeasesRespCells; infer_instance

instance leaseLeasesRespSubs_persistent (l : Loc) (c : LeaseLeasesRespC) :
    Persistent (leaseLeasesRespSubs (GF := GF) l c) := by
  unfold leaseLeasesRespSubs; infer_instance

instance leaseLeasesRespCells_timeless (l : Loc) (c : LeaseLeasesRespC) :
    Timeless (leaseLeasesRespCells (GF := GF) l c) := by
  unfold leaseLeasesRespCells; infer_instance

open Iris.ProofMode in
theorem leaseLeasesRespCells_agree (l : Loc) (c1 c2 : LeaseLeasesRespC) :
    leaseLeasesRespCells (GF := GF) l c1 ⊢ leaseLeasesRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.leases = c2.leases⌝ := by
  unfold leaseLeasesRespCells
  iintro ⟨%ph, %ss, %ps, H1, H3, H4, Hh, Hk⟩ ⟨%ph', %ss', %ps', H1', H3', H4', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1 e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := leaseStatusesFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseLeasesResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseLeasesResponse where
  cells l uf n := iprop(∃ c : LeaseLeasesRespC, leaseLeasesRespCells l c ∗ ⌜c.uf = uf ∧ leaseLeasesRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseLeasesRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseLeasesRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_leaseLeasesResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseLeasesResponse l uf n =
      iprop(∃ c : LeaseLeasesRespC, leaseLeasesRespCells l c ∗ ⌜c.uf = uf ∧ leaseLeasesRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseLeasesResponse` holding exactly `c`.** -/
def leaseLeasesRespRoC (l : Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseLeasesRespSubs l c ∗ pbMsg etcdserverpb.LeaseLeasesResponse l c.uf ∗
    ⌜ufWire leaseLeasesRespSchema c.uf⌝)

instance leaseLeasesRespRoC_persistent (l : Loc) (c : LeaseLeasesRespC) :
    Persistent (leaseLeasesRespRoC (GF := GF) l c) := by
  unfold leaseLeasesRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def leaseLeasesRespSubFresh (ph : Loc) (ps : List Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.leases, leaseStatusFresh p k)

instance leaseLeasesRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : LeaseLeasesRespC) :
    Persistent (leaseLeasesRespSubFresh (GF := GF) ph ps c) := by
  unfold leaseLeasesRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbLeaseLeasesRespC`'s
`PbCodecOk` witness). -/
def leaseLeasesRespFresh (l : Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.LeaseLeasesResponse l c.uf (leaseLeasesRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.LeaseLeasesResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.LeaseLeasesResponse, go!"Leases"] ↦□ ss ∗ ss ↦*□ ps ∗ leaseLeasesRespSubFresh ph ps c)

instance leaseLeasesRespFresh_persistent (l : Loc) (c : LeaseLeasesRespC) :
    Persistent (leaseLeasesRespFresh (GF := GF) l c) := by
  unfold leaseLeasesRespFresh; infer_instance

open Iris.ProofMode in
theorem leaseLeasesRespRoC_cells (l : Loc) (c : LeaseLeasesRespC) :
    leaseLeasesRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.LeaseLeasesResponse l c.uf (leaseLeasesRespSize c) := by
  rw [pbCells_leaseLeasesResp]
  unfold leaseLeasesRespRoC leaseLeasesRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseLeasesRespCells
    iexists ph, ss, ps
    iframe H1 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply leaseStatusesRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseLeasesResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def leaseLeasesRespOwnP (l : Loc) (c : LeaseLeasesRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseLeasesResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Leases' = ss ∧ v.sizeCache' = sc ∧
      ufWire leaseLeasesRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.leases, leaseStatusRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseLeasesResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseLeasesRespOwnC (l : Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), leaseLeasesRespOwnP l c sc ph ss ps)

/-- An owned `*LeaseLeasesResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseLeasesRespOwnFresh (l : Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      leaseLeasesRespOwnP l c (cacheStore (leaseLeasesRespSize c)) ph ss ps ∗ leaseLeasesRespSubFresh ph ps c)

/-- Any owned `*LeaseLeasesResponse`. -/
def leaseLeasesRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseLeasesResponse, l ↦ v)

/-- **A `*LeaseLeasesResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def leaseLeasesRespDecSt (l : Loc) (c : LeaseLeasesRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseLeasesResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    (∃ ps : List Loc, v.Leases' ↦* ps ∗ ownSliceCap Loc v.Leases' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.leases, leaseStatusDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem leaseLeasesRespDecSt_freeze (l : Loc) (c : LeaseLeasesRespC) (hu : leaseLeasesRespUfValid c) (E : CoPset) :
    leaseLeasesRespDecSt (GF := GF) l c ⊢ |={E}=> leaseLeasesRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold leaseLeasesRespDecSt leaseLeasesRespOwnC leaseLeasesRespOwnP
  iintro ⟨%v, Hl, Hh, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imod (leaseStatusesDec_freeze ps E c.leases hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.Leases', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem leaseLeasesRespDecSt_any (l : Loc) (c : LeaseLeasesRespC) :
    leaseLeasesRespDecSt (GF := GF) l c ⊢ leaseLeasesRespAny l := by
  unfold leaseLeasesRespDecSt leaseLeasesRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Leases` cloned and appended, `src`'s
unknown fields appended. -/
def leaseLeasesRespMergeC (c src : LeaseLeasesRespC) : LeaseLeasesRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.leases ++ src.leases,
   c.uf ++ src.uf⟩

theorem leaseLeasesRespMergeC_empty (src : LeaseLeasesRespC) : leaseLeasesRespMergeC leaseLeasesRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, u⟩ <;>
    simp only [leaseLeasesRespMergeC, leaseLeasesRespEmpty, hdrMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `LeaseLeasesResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def leaseLeasesRespTree (m : LeaseLeasesRespC) : VTree :=
  .strct etcdserverpb.LeaseLeasesResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Leases", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.LeaseStatus.ty))]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType etcdserverpb.LeaseStatus.ty) (m.leases.map fun k => .ptr etcdserverpb.LeaseStatus.ty (leaseStatusTree k))]

/-- The levels of a `LeaseLeasesResponse`: its own, its `Header`'s if present, each element's. -/
def leaseLeasesRespLevels (c : LeaseLeasesRespC) : List (FieldSchema × List w8) :=
  (leaseLeasesRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.leases.map fun k => (leaseStatusSchema, k.uf))

theorem leaseLeasesRespLevels_valid (c : LeaseLeasesRespC) :
    (∀ p ∈ leaseLeasesRespLevels c, ufWire p.1 p.2) ↔ leaseLeasesRespUfValid c := by
  rcases c with ⟨_ | h, ks, u⟩ <;> simp [leaseLeasesRespLevels, leaseLeasesRespUfValid]

open Iris.ProofMode in
theorem leaseLeasesRespRoC_valid (l : Loc) (c : LeaseLeasesRespC) :
    leaseLeasesRespRoC (GF := GF) l c ⊢ ⌜leaseLeasesRespUfValid c⌝ := by
  unfold leaseLeasesRespRoC leaseLeasesRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := leaseStatusesRoC_valid ps c.leases $$ Hk
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`LeaseLeasesResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseLeasesRespM : PbModelC GF where
  ty := etcdserverpb.LeaseLeasesResponse.ty
  M := LeaseLeasesRespC
  ro l m := iprop(∃ c, leaseLeasesRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseLeasesRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesResponse))
  dec l m := iprop(∃ c, leaseLeasesRespOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseLeasesRespC
  roC := leaseLeasesRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseLeasesRespLevels
  size := leaseLeasesRespSize
  tree := leaseLeasesRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseLeasesRespRoC_valid l c $$ H
    ipureintro
    exact (leaseLeasesRespLevels_valid c).2 Hu
  decC := leaseLeasesRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseLeasesResponse`'s encoder**: `leaseLeasesRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbLeaseLeasesRespC : PbTypeC GF where
  data := pbLeaseLeasesRespM
  encd := { enc := leaseLeasesRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseLeasesRespDecodeC_enc c ((leaseLeasesRespLevels_valid c).1 hu) hs, leaseLeasesRespEnc_length c⟩ }

/-- **`LeaseLeasesResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseLeasesRespO : PbOwned (pbLeaseLeasesRespC (GF := GF)) where
  ownC := leaseLeasesRespOwnC
  ownCFresh := leaseLeasesRespOwnFresh
  anyC := leaseLeasesRespAny

@[simp] theorem pbEncC_pbLeaseLeasesRespC (c : LeaseLeasesRespC) :
    pbEncC (pbLeaseLeasesRespC (GF := GF)) c = leaseLeasesRespEnc c := rfl
@[simp] theorem pbLeaseLeasesRespC_ty :
    (pbLeaseLeasesRespC (GF := GF)).data.ty = etcdserverpb.LeaseLeasesResponse.ty := rfl
@[simp] theorem pbLeaseLeasesRespC_roC : (pbLeaseLeasesRespC (GF := GF)).data.roC = leaseLeasesRespRoC := rfl
@[simp] theorem pbLeaseLeasesRespC_size : (pbLeaseLeasesRespC (GF := GF)).data.size = leaseLeasesRespSize := rfl
@[simp] theorem pbLeaseLeasesRespC_decC (l : Loc) (c : LeaseLeasesRespC) :
    (pbLeaseLeasesRespC (GF := GF)).data.decC l c = leaseLeasesRespOwnC l c := rfl
@[simp] theorem pbLeaseLeasesRespC_blank (l : Loc) :
    (pbLeaseLeasesRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesResponse)) := rfl
theorem pbLeaseLeasesRespC_ufValid (c : LeaseLeasesRespC) :
    (pbLeaseLeasesRespC (GF := GF)).data.ufValid c ↔ leaseLeasesRespUfValid c := leaseLeasesRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `LeaseLeasesResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Leases` frozen first. -/
theorem leaseLeasesRespOwnC_intro (l : Loc) (v : etcdserverpb.LeaseLeasesResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List LeaseStatusC) (ds du : DFrac) (uf : List w8) (hu : ufWire leaseLeasesRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Leases' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, leaseStatusRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      leaseLeasesRespOwnC (GF := GF) l ⟨oh, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold leaseLeasesRespOwnC leaseLeasesRespOwnP
  iexists v.sizeCache', v.Header', v.Leases', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial

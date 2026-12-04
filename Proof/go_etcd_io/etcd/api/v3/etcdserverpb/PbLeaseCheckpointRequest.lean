/-
**`etcdserverpb.LeaseCheckpointRequest` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04;
by the S4.1 recipe: `PbLeaseLeasesResponse.lean` without its `Header`, the elements `LeaseCheckpoint`s): the
elements of `Checkpoints` (`etcdserverpb.LeaseCheckpoint`) are always **frozen** (`leaseCheckpointRoC`), in the
frozen message and in the owned one alike; the decoder and `Clone` freeze the elements they build before handing
the message out.

- **The carrier**: the level's visible field `↦□` (`Checkpoints`), the slice's element pointers `↦*□`, each
  element's frozen fields (`leaseCheckpointFz`): timeless, and two carriers agree structurally
  (`leaseCheckpointsFz_agree`).
- **The witness** `leaseCheckpointReqFresh l c`: the level's flag and every element's
  (`leaseCheckpointReqSubFresh`).
- **Owned** (`leaseCheckpointReqOwnP l c sc ss ps`): the struct at `1`, its slice `ss` holding the element
  pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`leaseCheckpointReqDecSt`): the struct and every element owned whole (`leaseCheckpointDecSt`), the
  slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpoint

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseCheckpointRequest :=
  ⟨etcdserverpb.LeaseCheckpointRequest.ty⟩

theorem pbSchemaOf_leaseCheckpoint [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseCheckpoint.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseCheckpoint.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_leaseCheckpointReq [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseCheckpointRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseCheckpointRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `LeaseCheckpoint` element (as `PbPutResponse.lean`'s `kvFz`, `PbKeyValue.lean`'s `kvDecSt_freeze`) -/

/-- **A `LeaseCheckpoint`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def leaseCheckpointFz (p : Loc) (k : LeaseCheckpointC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ leaseCheckpointCells p k ∗
    ∃ us : GoSlice, p.[etcdserverpb.LeaseCheckpoint, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem leaseCheckpointRoC_fz (p : Loc) (k : LeaseCheckpointC) : leaseCheckpointRoC (GF := GF) p k ⊢ leaseCheckpointFz p k := by
  unfold leaseCheckpointRoC leaseCheckpointFz pbMsg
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
/-- **A decoded `LeaseCheckpoint`, frozen** (its unknown fields valid). -/
theorem leaseCheckpointDecSt_freeze (l : Loc) (c : LeaseCheckpointC) (hu : ufWire leaseCheckpointSchema c.uf) (E : CoPset) :
    leaseCheckpointDecSt (GF := GF) l c ⊢ |={E}=> leaseCheckpointRoC l c := by
  unfold leaseCheckpointDecSt leaseCheckpointRoC leaseCheckpointCells leaseCheckpointFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, us, sc⟩
  simp only at Hv ⊢
  obtain ⟨e1, e2⟩ := Hv
  subst e1 e2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Remaining_TTL with #H2
  imod pbMsg_alloc etcdserverpb.LeaseCheckpoint l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseCheckpoint.ty) c.uf
        rw [pbSchemaOf_leaseCheckpoint]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · isplitr
    · iexact H1
    · iexact H2
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `LeaseCheckpoint`es (as `DeleteRangeResponse`'s lists of `KeyValue`s) -/

instance leaseCheckpointFz_persistent (p : Loc) (k : LeaseCheckpointC) : Persistent (leaseCheckpointFz (GF := GF) p k) := by
  unfold leaseCheckpointFz; infer_instance

instance leaseCheckpointFz_timeless (p : Loc) (k : LeaseCheckpointC) : Timeless (leaseCheckpointFz (GF := GF) p k) := by
  unfold leaseCheckpointFz leaseCheckpointCells leaseCheckpointFields; infer_instance

open Iris.ProofMode in
theorem leaseCheckpointFz_agree (p : Loc) (k1 k2 : LeaseCheckpointC) : leaseCheckpointFz (GF := GF) p k1 ⊢ leaseCheckpointFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold leaseCheckpointFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := leaseCheckpointCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  rcases k1 with ⟨_, _, _⟩
  rcases k2 with ⟨_, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem leaseCheckpointsFz_agree (ps : List Loc) : ∀ ks1 ks2 : List LeaseCheckpointC,
    ([∗list] p;k ∈ ps;ks1, leaseCheckpointFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, leaseCheckpointFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := leaseCheckpointFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem leaseCheckpointsRoC_fz (ps : List Loc) (ks : List LeaseCheckpointC) :
    ([∗list] p;k ∈ ps;ks, leaseCheckpointRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, leaseCheckpointFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact leaseCheckpointRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem leaseCheckpointsRoC_valid (ps : List Loc) : ∀ ks : List LeaseCheckpointC,
    ([∗list] p;k ∈ ps;ks, leaseCheckpointRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire leaseCheckpointSchema k.uf⌝ := by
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
    iunfold leaseCheckpointRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `leaseCheckpointDecSt_freeze`). -/
theorem leaseCheckpointsDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List LeaseCheckpointC, (∀ k ∈ ks, ufWire leaseCheckpointSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, leaseCheckpointDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, leaseCheckpointRoC p k := by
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
    imod (leaseCheckpointDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def leaseCheckpointReqCells (l : Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.LeaseCheckpointRequest, go!"Checkpoints"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.checkpoints, leaseCheckpointFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def leaseCheckpointReqSubs (l : Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.LeaseCheckpointRequest, go!"Checkpoints"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.checkpoints, leaseCheckpointRoC p k)

instance leaseCheckpointReqCells_persistent (l : Loc) (c : LeaseCheckpointReqC) :
    Persistent (leaseCheckpointReqCells (GF := GF) l c) := by
  unfold leaseCheckpointReqCells; infer_instance

instance leaseCheckpointReqSubs_persistent (l : Loc) (c : LeaseCheckpointReqC) :
    Persistent (leaseCheckpointReqSubs (GF := GF) l c) := by
  unfold leaseCheckpointReqSubs; infer_instance

instance leaseCheckpointReqCells_timeless (l : Loc) (c : LeaseCheckpointReqC) :
    Timeless (leaseCheckpointReqCells (GF := GF) l c) := by
  unfold leaseCheckpointReqCells; infer_instance

open Iris.ProofMode in
theorem leaseCheckpointReqCells_agree (l : Loc) (c1 c2 : LeaseCheckpointReqC) :
    leaseCheckpointReqCells (GF := GF) l c1 ⊢ leaseCheckpointReqCells l c2 -∗
      ⌜c1.checkpoints = c2.checkpoints⌝ := by
  unfold leaseCheckpointReqCells
  iintro ⟨%ss, %ps, H3, H4, Hk⟩ ⟨%ss', %ps', H3', H4', Hk'⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a2 := leaseCheckpointsFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact a2

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseCheckpointReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseCheckpointRequest where
  cells l uf n := iprop(∃ c : LeaseCheckpointReqC, leaseCheckpointReqCells l c ∗ ⌜c.uf = uf ∧ leaseCheckpointReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseCheckpointReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseCheckpointReqSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_leaseCheckpointReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseCheckpointRequest l uf n =
      iprop(∃ c : LeaseCheckpointReqC, leaseCheckpointReqCells l c ∗ ⌜c.uf = uf ∧ leaseCheckpointReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseCheckpointRequest` holding exactly `c`.** -/
def leaseCheckpointReqRoC (l : Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseCheckpointReqSubs l c ∗ pbMsg etcdserverpb.LeaseCheckpointRequest l c.uf ∗
    ⌜ufWire leaseCheckpointReqSchema c.uf⌝)

instance leaseCheckpointReqRoC_persistent (l : Loc) (c : LeaseCheckpointReqC) :
    Persistent (leaseCheckpointReqRoC (GF := GF) l c) := by
  unfold leaseCheckpointReqRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: every element's. -/
def leaseCheckpointReqSubFresh (ps : List Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop([∗list] p;k ∈ ps;c.checkpoints, leaseCheckpointFresh p k)

instance leaseCheckpointReqSubFresh_persistent (ps : List Loc) (c : LeaseCheckpointReqC) :
    Persistent (leaseCheckpointReqSubFresh (GF := GF) ps c) := by
  unfold leaseCheckpointReqSubFresh; infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbLeaseCheckpointReqC`'s
`PbCodecOk` witness). -/
def leaseCheckpointReqFresh (l : Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop(pbFresh etcdserverpb.LeaseCheckpointRequest l c.uf (leaseCheckpointReqSize c) ∗
    ∃ (ss : GoSlice) (ps : List Loc),
      l.[etcdserverpb.LeaseCheckpointRequest, go!"Checkpoints"] ↦□ ss ∗ ss ↦*□ ps ∗ leaseCheckpointReqSubFresh ps c)

instance leaseCheckpointReqFresh_persistent (l : Loc) (c : LeaseCheckpointReqC) :
    Persistent (leaseCheckpointReqFresh (GF := GF) l c) := by
  unfold leaseCheckpointReqFresh; infer_instance

open Iris.ProofMode in
theorem leaseCheckpointReqRoC_cells (l : Loc) (c : LeaseCheckpointReqC) :
    leaseCheckpointReqRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.LeaseCheckpointRequest l c.uf (leaseCheckpointReqSize c) := by
  rw [pbCells_leaseCheckpointReq]
  unfold leaseCheckpointReqRoC leaseCheckpointReqSubs
  iintro ⟨-, ⟨%ss, %ps, #H3, #H4, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseCheckpointReqCells
    iexists ss, ps
    iframe H3 H4
    iapply leaseCheckpointsRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseCheckpointRequest` holding `c`**, its cache `sc`, its slice `ss` of frozen elements
`ps`. -/
def leaseCheckpointReqOwnP (l : Loc) (c : LeaseCheckpointReqC) (sc : w32) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseCheckpointRequest, l ↦ v ∗
    ⌜v.Checkpoints' = ss ∧ v.sizeCache' = sc ∧
      ufWire leaseCheckpointReqSchema c.uf⌝ ∗
    (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.checkpoints, leaseCheckpointRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseCheckpointRequest` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseCheckpointReqOwnC (l : Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop(∃ (sc : w32) (ss : GoSlice) (ps : List Loc), leaseCheckpointReqOwnP l c sc ss ps)

/-- An owned `*LeaseCheckpointRequest` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseCheckpointReqOwnFresh (l : Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
      leaseCheckpointReqOwnP l c (cacheStore (leaseCheckpointReqSize c)) ss ps ∗ leaseCheckpointReqSubFresh ps c)

/-- Any owned `*LeaseCheckpointRequest`. -/
def leaseCheckpointReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseCheckpointRequest, l ↦ v)

/-- **A `*LeaseCheckpointRequest` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def leaseCheckpointReqDecSt (l : Loc) (c : LeaseCheckpointReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseCheckpointRequest,
    l ↦ v ∗
    (∃ ps : List Loc, v.Checkpoints' ↦* ps ∗ ownSliceCap Loc v.Checkpoints' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.checkpoints, leaseCheckpointDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem leaseCheckpointReqDecSt_freeze (l : Loc) (c : LeaseCheckpointReqC) (hu : leaseCheckpointReqUfValid c) (E : CoPset) :
    leaseCheckpointReqDecSt (GF := GF) l c ⊢ |={E}=> leaseCheckpointReqOwnC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold leaseCheckpointReqDecSt leaseCheckpointReqOwnC leaseCheckpointReqOwnP
  iintro ⟨%v, Hl, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (leaseCheckpointsDec_freeze ps E c.checkpoints hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Checkpoints', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem leaseCheckpointReqDecSt_any (l : Loc) (c : LeaseCheckpointReqC) :
    leaseCheckpointReqDecSt (GF := GF) l c ⊢ leaseCheckpointReqAny l := by
  unfold leaseCheckpointReqDecSt leaseCheckpointReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): each element of `src`'s `Checkpoints` cloned and appended,
`src`'s unknown fields appended. -/
def leaseCheckpointReqMergeC (c src : LeaseCheckpointReqC) : LeaseCheckpointReqC :=
  ⟨c.checkpoints ++ src.checkpoints, c.uf ++ src.uf⟩

theorem leaseCheckpointReqMergeC_empty (src : LeaseCheckpointReqC) : leaseCheckpointReqMergeC leaseCheckpointReqEmpty src = src := by
  rcases src with ⟨ks, u⟩
  simp only [leaseCheckpointReqMergeC, leaseCheckpointReqEmpty, List.nil_append]

/-- **The store of a `LeaseCheckpointRequest`** (`Store.lean`): each element a pointer to its store (`nil` if
none). The unknown fields are not stored. -/
def leaseCheckpointReqTree (m : LeaseCheckpointReqC) : VTree :=
  .strct etcdserverpb.LeaseCheckpointRequest.ty
    [(go!"Checkpoints", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.LeaseCheckpoint.ty))]
    [sliceTree (go.GoType.PointerType etcdserverpb.LeaseCheckpoint.ty) (m.checkpoints.map fun k => .ptr etcdserverpb.LeaseCheckpoint.ty (leaseCheckpointTree k))]

/-- The levels of a `LeaseCheckpointRequest`: its own, each element's. -/
def leaseCheckpointReqLevels (c : LeaseCheckpointReqC) : List (FieldSchema × List w8) :=
  (leaseCheckpointReqSchema, c.uf) :: c.checkpoints.map fun k => (leaseCheckpointSchema, k.uf)

theorem leaseCheckpointReqLevels_valid (c : LeaseCheckpointReqC) :
    (∀ p ∈ leaseCheckpointReqLevels c, ufWire p.1 p.2) ↔ leaseCheckpointReqUfValid c := by
  rcases c with ⟨ks, u⟩; simp [leaseCheckpointReqLevels, leaseCheckpointReqUfValid]

open Iris.ProofMode in
theorem leaseCheckpointReqRoC_valid (l : Loc) (c : LeaseCheckpointReqC) :
    leaseCheckpointReqRoC (GF := GF) l c ⊢ ⌜leaseCheckpointReqUfValid c⌝ := by
  unfold leaseCheckpointReqRoC leaseCheckpointReqSubs
  iintro ⟨-, ⟨%ss, %ps, -, -, Hk⟩, -, %Hu⟩
  ihave %H2 := leaseCheckpointsRoC_valid ps c.checkpoints $$ Hk
  ipureintro; exact ⟨Hu, H2⟩

open Iris.ProofMode in
/-- **`LeaseCheckpointRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseCheckpointReqM : PbModelC GF where
  ty := etcdserverpb.LeaseCheckpointRequest.ty
  M := LeaseCheckpointReqC
  ro l m := iprop(∃ c, leaseCheckpointReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseCheckpointReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseCheckpointRequest))
  dec l m := iprop(∃ c, leaseCheckpointReqOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseCheckpointReqC
  roC := leaseCheckpointReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseCheckpointReqLevels
  size := leaseCheckpointReqSize
  tree := leaseCheckpointReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseCheckpointReqRoC_valid l c $$ H
    ipureintro
    exact (leaseCheckpointReqLevels_valid c).2 Hu
  decC := leaseCheckpointReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseCheckpointRequest`'s encoder**: `leaseCheckpointReqEnc`, its `enc_ok` the round trip (a theorem). -/
def pbLeaseCheckpointReqC : PbTypeC GF where
  data := pbLeaseCheckpointReqM
  encd := { enc := leaseCheckpointReqEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseCheckpointReqDecodeC_enc c ((leaseCheckpointReqLevels_valid c).1 hu) hs, leaseCheckpointReqEnc_length c⟩ }

/-- **`LeaseCheckpointRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseCheckpointReqO : PbOwned (pbLeaseCheckpointReqC (GF := GF)) where
  ownC := leaseCheckpointReqOwnC
  ownCFresh := leaseCheckpointReqOwnFresh
  anyC := leaseCheckpointReqAny

@[simp] theorem pbEncC_pbLeaseCheckpointReqC (c : LeaseCheckpointReqC) :
    pbEncC (pbLeaseCheckpointReqC (GF := GF)) c = leaseCheckpointReqEnc c := rfl
@[simp] theorem pbLeaseCheckpointReqC_ty :
    (pbLeaseCheckpointReqC (GF := GF)).data.ty = etcdserverpb.LeaseCheckpointRequest.ty := rfl
@[simp] theorem pbLeaseCheckpointReqC_roC : (pbLeaseCheckpointReqC (GF := GF)).data.roC = leaseCheckpointReqRoC := rfl
@[simp] theorem pbLeaseCheckpointReqC_size : (pbLeaseCheckpointReqC (GF := GF)).data.size = leaseCheckpointReqSize := rfl
@[simp] theorem pbLeaseCheckpointReqC_decC (l : Loc) (c : LeaseCheckpointReqC) :
    (pbLeaseCheckpointReqC (GF := GF)).data.decC l c = leaseCheckpointReqOwnC l c := rfl
@[simp] theorem pbLeaseCheckpointReqC_blank (l : Loc) :
    (pbLeaseCheckpointReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseCheckpointRequest)) := rfl
theorem pbLeaseCheckpointReqC_ufValid (c : LeaseCheckpointReqC) :
    (pbLeaseCheckpointReqC (GF := GF)).data.ufValid c ↔ leaseCheckpointReqUfValid c := leaseCheckpointReqLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `LeaseCheckpointRequest`** (`ownC`'s intro law, as
`putRespOwnC_intro`): the elements of its `Checkpoints` frozen first. -/
theorem leaseCheckpointReqOwnC_intro (l : Loc) (v : etcdserverpb.LeaseCheckpointRequest)
    (ps : List Loc) (ks : List LeaseCheckpointC) (ds du : DFrac) (uf : List w8) (hu : ufWire leaseCheckpointReqSchema uf) :
    l ↦ v ∗ v.Checkpoints' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, leaseCheckpointRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      leaseCheckpointReqOwnC (GF := GF) l ⟨ks, uf⟩ := by
  iintro ⟨Hl, Hps, Hks, Hu⟩
  unfold leaseCheckpointReqOwnC leaseCheckpointReqOwnP
  iexists v.sizeCache', v.Checkpoints', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial

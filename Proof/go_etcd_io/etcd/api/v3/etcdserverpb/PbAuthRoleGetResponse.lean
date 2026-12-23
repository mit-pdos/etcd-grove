/-
**`etcdserverpb.AuthRoleGetResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04, `LeaseLeasesResponse`'s files with the elements `authpb.Permission`, batch D;
by the S4.1 recipe: `PbDeleteRangeResponse.lean` without its varint, the elements `Permission`s): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Perm` (`authpb.Permission`) are always
**frozen** (`hdrRoC`, `permRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out.

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Perm`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `permFz`):
  timeless, and two carriers agree structurally (`permsFz_agree`).
- **The witness** `authRoleGetRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `authRoleGetRespSubFresh`).
- **Owned** (`authRoleGetRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`authRoleGetRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `permDecSt`), the slice owned with its capacity (the decoder appends to it).

The elements' decoded size is at most twice their bytes (`Permission`'s enum), so the message's is too
(`authRoleGetRespDecodeC_size`, as `WatchResponse`'s); a content always marshals (no string).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleGetResponse :=
  ⟨etcdserverpb.AuthRoleGetResponse.ty⟩

theorem pbSchemaOf_perm [GooseExts] [GoGlobalContext] :
    pbSchemaOf authpb.Permission.ty = [] := by
  unfold pbSchemaOf authpb.Permission.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_authRoleGetResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthRoleGetResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthRoleGetResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `Permission` element (as `PbPutResponse.lean`'s `kvFz`, `PbKeyValue.lean`'s `kvDecSt_freeze`) -/

/-- **A `Permission`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def permFz (p : Loc) (k : PermC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ permCells p k ∗
    ∃ us : GoSlice, p.[authpb.Permission, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem permRoC_fz (p : Loc) (k : PermC) : permRoC (GF := GF) p k ⊢ permFz p k := by
  unfold permRoC permFz pbMsg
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
/-- **A decoded `Permission`, frozen** (its unknown fields valid). -/
theorem permDecSt_freeze (l : Loc) (c : PermC) (hu : ufWire permSchema c.uf) (E : CoPset) :
    permDecSt (GF := GF) l c ⊢ |={E}=> permRoC l c := by
  unfold permDecSt permRoC permCells permFields
  iintro ⟨%v, Hl, HB2, HB3, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, s2, s3, us, sc⟩
  obtain ⟨Hv, -⟩ := Hv
  simp only at Hv ⊢
  subst Hv
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PermType with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #H3
  imod ownSlice_persist _ _ _ $$ HB2 with #HB2
  imod ownSlice_persist _ _ _ $$ HB3 with #HB3
  imod pbMsg_alloc authpb.Permission l st sc us c.uf E
    (by show ufWire (pbSchemaOf authpb.Permission.ty) c.uf
        rw [pbSchemaOf_perm]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s2, s3
    iframe H1 H2 H3 HB2 HB3
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `Permission`s (as `DeleteRangeResponse`'s lists of `KeyValue`s) -/

instance permFz_persistent (p : Loc) (k : PermC) : Persistent (permFz (GF := GF) p k) := by
  unfold permFz; infer_instance

instance permFz_timeless (p : Loc) (k : PermC) : Timeless (permFz (GF := GF) p k) := by
  unfold permFz permCells permFields; infer_instance

open Iris.ProofMode in
theorem permFz_agree (p : Loc) (k1 k2 : PermC) : permFz (GF := GF) p k1 ⊢ permFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold permFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := permCells_agree _ k1 k2 $$ H1 H2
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
theorem permsFz_agree (ps : List Loc) : ∀ ks1 ks2 : List PermC,
    ([∗list] p;k ∈ ps;ks1, permFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, permFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := permFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem permsRoC_fz (ps : List Loc) (ks : List PermC) :
    ([∗list] p;k ∈ ps;ks, permRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, permFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact permRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem permsRoC_valid (ps : List Loc) : ∀ ks : List PermC,
    ([∗list] p;k ∈ ps;ks, permRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire permSchema k.uf⌝ := by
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
    iunfold permRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `permDecSt_freeze`). -/
theorem permsDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List PermC, (∀ k ∈ ks, ufWire permSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, permDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, permRoC p k := by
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
    imod (permDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def authRoleGetRespCells (l : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.AuthRoleGetResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthRoleGetResponse, go!"Perm"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.perm, permFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def authRoleGetRespSubs (l : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.AuthRoleGetResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthRoleGetResponse, go!"Perm"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.perm, permRoC p k)

instance authRoleGetRespCells_persistent (l : Loc) (c : AuthRoleGetRespC) :
    Persistent (authRoleGetRespCells (GF := GF) l c) := by
  unfold authRoleGetRespCells; infer_instance

instance authRoleGetRespSubs_persistent (l : Loc) (c : AuthRoleGetRespC) :
    Persistent (authRoleGetRespSubs (GF := GF) l c) := by
  unfold authRoleGetRespSubs; infer_instance

instance authRoleGetRespCells_timeless (l : Loc) (c : AuthRoleGetRespC) :
    Timeless (authRoleGetRespCells (GF := GF) l c) := by
  unfold authRoleGetRespCells; infer_instance

open Iris.ProofMode in
theorem authRoleGetRespCells_agree (l : Loc) (c1 c2 : AuthRoleGetRespC) :
    authRoleGetRespCells (GF := GF) l c1 ⊢ authRoleGetRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.perm = c2.perm⌝ := by
  unfold authRoleGetRespCells
  iintro ⟨%ph, %ss, %ps, H1, H3, H4, Hh, Hk⟩ ⟨%ph', %ss', %ps', H1', H3', H4', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1 e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := permsFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authRoleGetResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleGetResponse where
  cells l uf n := iprop(∃ c : AuthRoleGetRespC, authRoleGetRespCells l c ∗ ⌜c.uf = uf ∧ authRoleGetRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleGetRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authRoleGetRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_authRoleGetResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleGetResponse l uf n =
      iprop(∃ c : AuthRoleGetRespC, authRoleGetRespCells l c ∗ ⌜c.uf = uf ∧ authRoleGetRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleGetResponse` holding exactly `c`.** -/
def authRoleGetRespRoC (l : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleGetRespSubs l c ∗ pbMsg etcdserverpb.AuthRoleGetResponse l c.uf ∗
    ⌜ufWire authRoleGetRespSchema c.uf⌝)

instance authRoleGetRespRoC_persistent (l : Loc) (c : AuthRoleGetRespC) :
    Persistent (authRoleGetRespRoC (GF := GF) l c) := by
  unfold authRoleGetRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def authRoleGetRespSubFresh (ph : Loc) (ps : List Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.perm, permFresh p k)

instance authRoleGetRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : AuthRoleGetRespC) :
    Persistent (authRoleGetRespSubFresh (GF := GF) ph ps c) := by
  unfold authRoleGetRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAuthRoleGetRespC`'s
`PbCodecOk` witness). -/
def authRoleGetRespFresh (l : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthRoleGetResponse l c.uf (authRoleGetRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.AuthRoleGetResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.AuthRoleGetResponse, go!"Perm"] ↦□ ss ∗ ss ↦*□ ps ∗ authRoleGetRespSubFresh ph ps c)

instance authRoleGetRespFresh_persistent (l : Loc) (c : AuthRoleGetRespC) :
    Persistent (authRoleGetRespFresh (GF := GF) l c) := by
  unfold authRoleGetRespFresh; infer_instance

open Iris.ProofMode in
theorem authRoleGetRespRoC_cells (l : Loc) (c : AuthRoleGetRespC) :
    authRoleGetRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthRoleGetResponse l c.uf (authRoleGetRespSize c) := by
  rw [pbCells_authRoleGetResp]
  unfold authRoleGetRespRoC authRoleGetRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold authRoleGetRespCells
    iexists ph, ss, ps
    iframe H1 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply permsRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthRoleGetResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def authRoleGetRespOwnP (l : Loc) (c : AuthRoleGetRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGetResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Perm' = ss ∧ v.sizeCache' = sc ∧
      ufWire authRoleGetRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.perm, permRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthRoleGetResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authRoleGetRespOwnC (l : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), authRoleGetRespOwnP l c sc ph ss ps)

/-- An owned `*AuthRoleGetResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authRoleGetRespOwnFresh (l : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      authRoleGetRespOwnP l c (cacheStore (authRoleGetRespSize c)) ph ss ps ∗ authRoleGetRespSubFresh ph ps c)

/-- Any owned `*AuthRoleGetResponse`. -/
def authRoleGetRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleGetResponse, l ↦ v)

/-- **A `*AuthRoleGetResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def authRoleGetRespDecSt (l : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGetResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    (∃ ps : List Loc, v.Perm' ↦* ps ∗ ownSliceCap Loc v.Perm' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.perm, permDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem authRoleGetRespDecSt_freeze (l : Loc) (c : AuthRoleGetRespC) (hu : authRoleGetRespUfValid c) (E : CoPset) :
    authRoleGetRespDecSt (GF := GF) l c ⊢ |={E}=> authRoleGetRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold authRoleGetRespDecSt authRoleGetRespOwnC authRoleGetRespOwnP
  iintro ⟨%v, Hl, Hh, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imod (permsDec_freeze ps E c.perm hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.Perm', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem authRoleGetRespDecSt_any (l : Loc) (c : AuthRoleGetRespC) :
    authRoleGetRespDecSt (GF := GF) l c ⊢ authRoleGetRespAny l := by
  unfold authRoleGetRespDecSt authRoleGetRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Perm` cloned and appended, `src`'s
unknown fields appended. -/
def authRoleGetRespMergeC (c src : AuthRoleGetRespC) : AuthRoleGetRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.perm ++ src.perm,
   c.uf ++ src.uf⟩

theorem authRoleGetRespMergeC_empty (src : AuthRoleGetRespC) : authRoleGetRespMergeC authRoleGetRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, u⟩ <;>
    simp only [authRoleGetRespMergeC, authRoleGetRespEmpty, hdrMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `AuthRoleGetResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def authRoleGetRespTree (m : AuthRoleGetRespC) : VTree :=
  .strct etcdserverpb.AuthRoleGetResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Perm", go.GoType.SliceType (go.GoType.PointerType authpb.Permission.ty))]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType authpb.Permission.ty) (m.perm.map fun k => .ptr authpb.Permission.ty (permTree k))]

/-- The levels of a `AuthRoleGetResponse`: its own, its `Header`'s if present, each element's. -/
def authRoleGetRespLevels (c : AuthRoleGetRespC) : List (FieldSchema × List w8) :=
  (authRoleGetRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.perm.map fun k => (permSchema, k.uf))

theorem authRoleGetRespLevels_valid (c : AuthRoleGetRespC) :
    (∀ p ∈ authRoleGetRespLevels c, ufWire p.1 p.2) ↔ authRoleGetRespUfValid c := by
  rcases c with ⟨_ | h, ks, u⟩ <;> simp [authRoleGetRespLevels, authRoleGetRespUfValid]

open Iris.ProofMode in
theorem authRoleGetRespRoC_valid (l : Loc) (c : AuthRoleGetRespC) :
    authRoleGetRespRoC (GF := GF) l c ⊢ ⌜authRoleGetRespUfValid c⌝ := by
  unfold authRoleGetRespRoC authRoleGetRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := permsRoC_valid ps c.perm $$ Hk
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`AuthRoleGetResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleGetRespM : PbModelC GF where
  ty := etcdserverpb.AuthRoleGetResponse.ty
  M := AuthRoleGetRespC
  ro l m := iprop(∃ c, authRoleGetRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authRoleGetRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleGetResponse))
  dec l m := iprop(∃ c, authRoleGetRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleGetRespC
  roC := authRoleGetRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authRoleGetRespLevels
  size := authRoleGetRespSize
  tree := authRoleGetRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authRoleGetRespRoC_valid l c $$ H
    ipureintro
    exact (authRoleGetRespLevels_valid c).2 Hu
  decC := authRoleGetRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleGetResponse`'s encoder**: `authRoleGetRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbAuthRoleGetRespC : PbTypeC GF where
  data := pbAuthRoleGetRespM
  encd := { enc := authRoleGetRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨authRoleGetRespDecodeC_enc c ((authRoleGetRespLevels_valid c).1 hu) hs, authRoleGetRespEnc_length c⟩ }

/-- **`AuthRoleGetResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleGetRespO : PbOwned (pbAuthRoleGetRespC (GF := GF)) where
  ownC := authRoleGetRespOwnC
  ownCFresh := authRoleGetRespOwnFresh
  anyC := authRoleGetRespAny

@[simp] theorem pbEncC_pbAuthRoleGetRespC (c : AuthRoleGetRespC) :
    pbEncC (pbAuthRoleGetRespC (GF := GF)) c = authRoleGetRespEnc c := rfl
@[simp] theorem pbAuthRoleGetRespC_ty :
    (pbAuthRoleGetRespC (GF := GF)).data.ty = etcdserverpb.AuthRoleGetResponse.ty := rfl
@[simp] theorem pbAuthRoleGetRespC_roC : (pbAuthRoleGetRespC (GF := GF)).data.roC = authRoleGetRespRoC := rfl
@[simp] theorem pbAuthRoleGetRespC_size : (pbAuthRoleGetRespC (GF := GF)).data.size = authRoleGetRespSize := rfl
@[simp] theorem pbAuthRoleGetRespC_decC (l : Loc) (c : AuthRoleGetRespC) :
    (pbAuthRoleGetRespC (GF := GF)).data.decC l c = authRoleGetRespOwnC l c := rfl
@[simp] theorem pbAuthRoleGetRespC_blank (l : Loc) :
    (pbAuthRoleGetRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleGetResponse)) := rfl
theorem pbAuthRoleGetRespC_ufValid (c : AuthRoleGetRespC) :
    (pbAuthRoleGetRespC (GF := GF)).data.ufValid c ↔ authRoleGetRespUfValid c := authRoleGetRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `AuthRoleGetResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Perm` frozen first. -/
theorem authRoleGetRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleGetResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List PermC) (ds du : DFrac) (uf : List w8) (hu : ufWire authRoleGetRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Perm' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, permRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      authRoleGetRespOwnC (GF := GF) l ⟨oh, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold authRoleGetRespOwnC authRoleGetRespOwnP
  iexists v.sizeCache', v.Header', v.Perm', ps, v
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

/-
**`etcdserverpb.AlarmResponse` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04;
`PbLeaseLeasesResponse.lean` with `AlarmMember` elements in place of `LeaseStatus`es): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Alarms` (`etcdserverpb.AlarmMember`) are always
**frozen** (`hdrRoC`, `alarmMemRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out.

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Alarms`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `alarmMemFz`):
  timeless, and two carriers agree structurally (`alarmMemsFz_agree`).
- **The witness** `alarmRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `alarmRespSubFresh`).
- **Owned** (`alarmRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`alarmRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `alarmMemDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMember

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AlarmResponse :=
  ⟨etcdserverpb.AlarmResponse.ty⟩

theorem pbSchemaOf_alarmMem [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AlarmMember.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AlarmMember.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_alarmResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AlarmResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AlarmResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `AlarmMember` element (as `PbPutResponse.lean`'s `kvFz`, `PbKeyValue.lean`'s `kvDecSt_freeze`) -/

/-- **A `AlarmMember`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def alarmMemFz (p : Loc) (k : AlarmMemC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ alarmMemCells p k ∗
    ∃ us : GoSlice, p.[etcdserverpb.AlarmMember, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem alarmMemRoC_fz (p : Loc) (k : AlarmMemC) : alarmMemRoC (GF := GF) p k ⊢ alarmMemFz p k := by
  unfold alarmMemRoC alarmMemFz pbMsg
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
/-- **A decoded `AlarmMember`, frozen** (its unknown fields valid). -/
theorem alarmMemDecSt_freeze (l : Loc) (c : AlarmMemC) (hu : ufWire alarmMemSchema c.uf) (E : CoPset) :
    alarmMemDecSt (GF := GF) l c ⊢ |={E}=> alarmMemRoC l c := by
  unfold alarmMemDecSt alarmMemRoC alarmMemCells alarmMemFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, us, sc⟩
  simp only at Hv ⊢
  obtain ⟨h1, h2⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MemberID with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Alarm with #H2
  imod pbMsg_alloc etcdserverpb.AlarmMember l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.AlarmMember.ty) c.uf
        rw [pbSchemaOf_alarmMem]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe H1 H2
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `AlarmMember`s (as `DeleteRangeResponse`'s lists of `KeyValue`s) -/

instance alarmMemFz_persistent (p : Loc) (k : AlarmMemC) : Persistent (alarmMemFz (GF := GF) p k) := by
  unfold alarmMemFz; infer_instance

instance alarmMemFz_timeless (p : Loc) (k : AlarmMemC) : Timeless (alarmMemFz (GF := GF) p k) := by
  unfold alarmMemFz alarmMemCells alarmMemFields; infer_instance

open Iris.ProofMode in
theorem alarmMemFz_agree (p : Loc) (k1 k2 : AlarmMemC) : alarmMemFz (GF := GF) p k1 ⊢ alarmMemFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold alarmMemFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := alarmMemCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  rcases k1 with ⟨_, _, _⟩
  rcases k2 with ⟨_, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem alarmMemsFz_agree (ps : List Loc) : ∀ ks1 ks2 : List AlarmMemC,
    ([∗list] p;k ∈ ps;ks1, alarmMemFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, alarmMemFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := alarmMemFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem alarmMemsRoC_fz (ps : List Loc) (ks : List AlarmMemC) :
    ([∗list] p;k ∈ ps;ks, alarmMemRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, alarmMemFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact alarmMemRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem alarmMemsRoC_valid (ps : List Loc) : ∀ ks : List AlarmMemC,
    ([∗list] p;k ∈ ps;ks, alarmMemRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire alarmMemSchema k.uf⌝ := by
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
    iunfold alarmMemRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `alarmMemDecSt_freeze`). -/
theorem alarmMemsDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List AlarmMemC, (∀ k ∈ ks, ufWire alarmMemSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, alarmMemDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, alarmMemRoC p k := by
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
    imod (alarmMemDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def alarmRespCells (l : Loc) (c : AlarmRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.AlarmResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AlarmResponse, go!"Alarms"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.alarms, alarmMemFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def alarmRespSubs (l : Loc) (c : AlarmRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.AlarmResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AlarmResponse, go!"Alarms"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.alarms, alarmMemRoC p k)

instance alarmRespCells_persistent (l : Loc) (c : AlarmRespC) :
    Persistent (alarmRespCells (GF := GF) l c) := by
  unfold alarmRespCells; infer_instance

instance alarmRespSubs_persistent (l : Loc) (c : AlarmRespC) :
    Persistent (alarmRespSubs (GF := GF) l c) := by
  unfold alarmRespSubs; infer_instance

instance alarmRespCells_timeless (l : Loc) (c : AlarmRespC) :
    Timeless (alarmRespCells (GF := GF) l c) := by
  unfold alarmRespCells; infer_instance

open Iris.ProofMode in
theorem alarmRespCells_agree (l : Loc) (c1 c2 : AlarmRespC) :
    alarmRespCells (GF := GF) l c1 ⊢ alarmRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.alarms = c2.alarms⌝ := by
  unfold alarmRespCells
  iintro ⟨%ph, %ss, %ps, H1, H3, H4, Hh, Hk⟩ ⟨%ph', %ss', %ps', H1', H3', H4', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1 e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := alarmMemsFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_alarmResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AlarmResponse where
  cells l uf n := iprop(∃ c : AlarmRespC, alarmRespCells l c ∗ ⌜c.uf = uf ∧ alarmRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := alarmRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold alarmRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_alarmResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AlarmResponse l uf n =
      iprop(∃ c : AlarmRespC, alarmRespCells l c ∗ ⌜c.uf = uf ∧ alarmRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AlarmResponse` holding exactly `c`.** -/
def alarmRespRoC (l : Loc) (c : AlarmRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ alarmRespSubs l c ∗ pbMsg etcdserverpb.AlarmResponse l c.uf ∗
    ⌜ufWire alarmRespSchema c.uf⌝)

instance alarmRespRoC_persistent (l : Loc) (c : AlarmRespC) :
    Persistent (alarmRespRoC (GF := GF) l c) := by
  unfold alarmRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def alarmRespSubFresh (ph : Loc) (ps : List Loc) (c : AlarmRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.alarms, alarmMemFresh p k)

instance alarmRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : AlarmRespC) :
    Persistent (alarmRespSubFresh (GF := GF) ph ps c) := by
  unfold alarmRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbAlarmRespC`'s
`PbCodecOk` witness). -/
def alarmRespFresh (l : Loc) (c : AlarmRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AlarmResponse l c.uf (alarmRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.AlarmResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.AlarmResponse, go!"Alarms"] ↦□ ss ∗ ss ↦*□ ps ∗ alarmRespSubFresh ph ps c)

instance alarmRespFresh_persistent (l : Loc) (c : AlarmRespC) :
    Persistent (alarmRespFresh (GF := GF) l c) := by
  unfold alarmRespFresh; infer_instance

open Iris.ProofMode in
theorem alarmRespRoC_cells (l : Loc) (c : AlarmRespC) :
    alarmRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AlarmResponse l c.uf (alarmRespSize c) := by
  rw [pbCells_alarmResp]
  unfold alarmRespRoC alarmRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold alarmRespCells
    iexists ph, ss, ps
    iframe H1 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply alarmMemsRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AlarmResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def alarmRespOwnP (l : Loc) (c : AlarmRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.AlarmResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Alarms' = ss ∧ v.sizeCache' = sc ∧
      ufWire alarmRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.alarms, alarmMemRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AlarmResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def alarmRespOwnC (l : Loc) (c : AlarmRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), alarmRespOwnP l c sc ph ss ps)

/-- An owned `*AlarmResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def alarmRespOwnFresh (l : Loc) (c : AlarmRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      alarmRespOwnP l c (cacheStore (alarmRespSize c)) ph ss ps ∗ alarmRespSubFresh ph ps c)

/-- Any owned `*AlarmResponse`. -/
def alarmRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AlarmResponse, l ↦ v)

/-- **A `*AlarmResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def alarmRespDecSt (l : Loc) (c : AlarmRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AlarmResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    (∃ ps : List Loc, v.Alarms' ↦* ps ∗ ownSliceCap Loc v.Alarms' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.alarms, alarmMemDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem alarmRespDecSt_freeze (l : Loc) (c : AlarmRespC) (hu : alarmRespUfValid c) (E : CoPset) :
    alarmRespDecSt (GF := GF) l c ⊢ |={E}=> alarmRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold alarmRespDecSt alarmRespOwnC alarmRespOwnP
  iintro ⟨%v, Hl, Hh, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imod (alarmMemsDec_freeze ps E c.alarms hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.Alarms', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem alarmRespDecSt_any (l : Loc) (c : AlarmRespC) :
    alarmRespDecSt (GF := GF) l c ⊢ alarmRespAny l := by
  unfold alarmRespDecSt alarmRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Alarms` cloned and appended, `src`'s
unknown fields appended. -/
def alarmRespMergeC (c src : AlarmRespC) : AlarmRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.alarms ++ src.alarms,
   c.uf ++ src.uf⟩

theorem alarmRespMergeC_empty (src : AlarmRespC) : alarmRespMergeC alarmRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, u⟩ <;>
    simp only [alarmRespMergeC, alarmRespEmpty, hdrMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `AlarmResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def alarmRespTree (m : AlarmRespC) : VTree :=
  .strct etcdserverpb.AlarmResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Alarms", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.AlarmMember.ty))]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType etcdserverpb.AlarmMember.ty) (m.alarms.map fun k => .ptr etcdserverpb.AlarmMember.ty (alarmMemTree k))]

/-- The levels of a `AlarmResponse`: its own, its `Header`'s if present, each element's. -/
def alarmRespLevels (c : AlarmRespC) : List (FieldSchema × List w8) :=
  (alarmRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.alarms.map fun k => (alarmMemSchema, k.uf))

theorem alarmRespLevels_valid (c : AlarmRespC) :
    (∀ p ∈ alarmRespLevels c, ufWire p.1 p.2) ↔ alarmRespUfValid c := by
  rcases c with ⟨_ | h, ks, u⟩ <;> simp [alarmRespLevels, alarmRespUfValid]

open Iris.ProofMode in
theorem alarmRespRoC_valid (l : Loc) (c : AlarmRespC) :
    alarmRespRoC (GF := GF) l c ⊢ ⌜alarmRespUfValid c⌝ := by
  unfold alarmRespRoC alarmRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := alarmMemsRoC_valid ps c.alarms $$ Hk
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`AlarmResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAlarmRespM : PbModelC GF where
  ty := etcdserverpb.AlarmResponse.ty
  M := AlarmRespC
  ro l m := iprop(∃ c, alarmRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := alarmRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AlarmResponse))
  dec l m := iprop(∃ c, alarmRespOwnC l c ∗ ⌜id c = m⌝)
  C := AlarmRespC
  roC := alarmRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := alarmRespLevels
  size := alarmRespSize
  tree := alarmRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := alarmRespRoC_valid l c $$ H
    ipureintro
    exact (alarmRespLevels_valid c).2 Hu
  decC := alarmRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AlarmResponse`'s encoder**: `alarmRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbAlarmRespC : PbTypeC GF where
  data := pbAlarmRespM
  encd := { enc := alarmRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨alarmRespDecodeC_enc c ((alarmRespLevels_valid c).1 hu) hs, alarmRespEnc_length c⟩ }

/-- **`AlarmResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAlarmRespO : PbOwned (pbAlarmRespC (GF := GF)) where
  ownC := alarmRespOwnC
  ownCFresh := alarmRespOwnFresh
  anyC := alarmRespAny

@[simp] theorem pbEncC_pbAlarmRespC (c : AlarmRespC) :
    pbEncC (pbAlarmRespC (GF := GF)) c = alarmRespEnc c := rfl
@[simp] theorem pbAlarmRespC_ty :
    (pbAlarmRespC (GF := GF)).data.ty = etcdserverpb.AlarmResponse.ty := rfl
@[simp] theorem pbAlarmRespC_roC : (pbAlarmRespC (GF := GF)).data.roC = alarmRespRoC := rfl
@[simp] theorem pbAlarmRespC_size : (pbAlarmRespC (GF := GF)).data.size = alarmRespSize := rfl
@[simp] theorem pbAlarmRespC_decC (l : Loc) (c : AlarmRespC) :
    (pbAlarmRespC (GF := GF)).data.decC l c = alarmRespOwnC l c := rfl
@[simp] theorem pbAlarmRespC_blank (l : Loc) :
    (pbAlarmRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AlarmResponse)) := rfl
theorem pbAlarmRespC_ufValid (c : AlarmRespC) :
    (pbAlarmRespC (GF := GF)).data.ufValid c ↔ alarmRespUfValid c := alarmRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `AlarmResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Alarms` frozen first. -/
theorem alarmRespOwnC_intro (l : Loc) (v : etcdserverpb.AlarmResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List AlarmMemC) (ds du : DFrac) (uf : List w8) (hu : ufWire alarmRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Alarms' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, alarmMemRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      alarmRespOwnC (GF := GF) l ⟨oh, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold alarmRespOwnC alarmRespOwnP
  iexists v.sizeCache', v.Header', v.Alarms', ps, v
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

/-
**`etcdserverpb.StatusResponse` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04,
pb37-h-s43r; `PbMemberAddResponse.lean` with its second sub-message a `DowngradeInfo` (`optDowngradeInfo`,
`PbDowngradeInfo.lean`), its repeated `Member` replaced by `PbMember.lean`'s value fields: the scalars and strings
held in the struct (`statusRespVals`), the `Errors` slice of strings). Its sub-messages `Header`
(`ResponseHeader`) and `DowngradeInfo` are always **frozen** (`hdrRoC`, `downgradeInfoRoC`), in the frozen
message and in the owned one alike; the decoder freezes them before handing the message out. A content
**marshals** iff its strings are UTF-8 (`statusRespStrValid`).

- **The carrier** (`statusRespCells`): the level's visible fields `↦□` (`statusRespFields`), the `Errors`
  slice's strings `↦*□`, the present sub-messages' frozen fields (`hdrFz`, `downgradeInfoFz`): timeless.
- **The witness** `statusRespFresh l c`: the level's flag and each present sub-message's.
- **Owned** (`statusRespOwnP l c sc ph pd`): the struct at `1` holding `c`'s values, its sub-message pointers
  `ph`, `pd` (frozen sub-messages), its `Errors` and unknown fields at some fractions.
- **Decoded** (`statusRespDecSt`): the struct, the sub-messages (`hdrDecSt`, `downgradeInfoDecSt`), the `Errors`
  slice and the unknown fields owned whole, with their capacities (the decoder appends to them).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.StatusResponse :=
  ⟨etcdserverpb.StatusResponse.ty⟩

theorem pbSchemaOf_statusResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.StatusResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.StatusResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **A `*StatusResponse`'s visible fields at `dq`**: the values `c`'s, the sub-message pointers `ph`, `pd`, the
`Errors` slice `ss`. -/
def statusRespFields (l : Loc) (dq : DFrac) (ph pd : Loc) (ss : GoSlice) (c : StatusRespC) : IProp GF :=
  iprop(l.[etcdserverpb.StatusResponse, go!"Header"] ↦{dq} ph ∗
    l.[etcdserverpb.StatusResponse, go!"Version"] ↦{dq} c.version ∗
    l.[etcdserverpb.StatusResponse, go!"DbSize"] ↦{dq} c.dbSize ∗
    l.[etcdserverpb.StatusResponse, go!"Leader"] ↦{dq} c.leader ∗
    l.[etcdserverpb.StatusResponse, go!"RaftIndex"] ↦{dq} c.raftIndex ∗
    l.[etcdserverpb.StatusResponse, go!"RaftTerm"] ↦{dq} c.raftTerm ∗
    l.[etcdserverpb.StatusResponse, go!"RaftAppliedIndex"] ↦{dq} c.raftAppliedIndex ∗
    l.[etcdserverpb.StatusResponse, go!"Errors"] ↦{dq} ss ∗
    l.[etcdserverpb.StatusResponse, go!"DbSizeInUse"] ↦{dq} c.dbSizeInUse ∗
    l.[etcdserverpb.StatusResponse, go!"IsLearner"] ↦{dq} c.isLearner ∗
    l.[etcdserverpb.StatusResponse, go!"StorageVersion"] ↦{dq} c.storageVersion ∗
    l.[etcdserverpb.StatusResponse, go!"DbSizeQuota"] ↦{dq} c.dbSizeQuota ∗
    l.[etcdserverpb.StatusResponse, go!"DowngradeInfo"] ↦{dq} pd)

/-- **The struct's values are `c`'s** (its scalars and strings). -/
def statusRespVals (v : etcdserverpb.StatusResponse) (c : StatusRespC) : Prop :=
  v.Version' = c.version ∧ v.DbSize' = c.dbSize ∧ v.Leader' = c.leader ∧ v.RaftIndex' = c.raftIndex ∧ v.RaftTerm' = c.raftTerm ∧ v.RaftAppliedIndex' = c.raftAppliedIndex ∧ v.DbSizeInUse' = c.dbSizeInUse ∧ v.IsLearner' = c.isLearner ∧ v.StorageVersion' = c.storageVersion ∧ v.DbSizeQuota' = c.dbSizeQuota

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def statusRespCells (l : Loc) (c : StatusRespC) : IProp GF :=
  iprop(∃ (ph pd : Loc) (ss : GoSlice), statusRespFields l DFrac.discard ph pd ss c ∗ ss ↦*□ c.errors ∗
    optHdrFz ph c.header ∗ optDowngradeInfoFz pd c.downgradeInfo)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def statusRespSubs (l : Loc) (c : StatusRespC) : IProp GF :=
  iprop(∃ (ph pd : Loc) (ss : GoSlice), statusRespFields l DFrac.discard ph pd ss c ∗ ss ↦*□ c.errors ∗
    optHdr ph c.header ∗ optDowngradeInfo pd c.downgradeInfo)

instance statusRespFields_persistent (l : Loc) (ph pd : Loc) (ss : GoSlice) (c : StatusRespC) :
    Persistent (statusRespFields (GF := GF) l DFrac.discard ph pd ss c) := by
  unfold statusRespFields; infer_instance

instance statusRespCells_persistent (l : Loc) (c : StatusRespC) :
    Persistent (statusRespCells (GF := GF) l c) := by
  unfold statusRespCells; infer_instance

instance statusRespSubs_persistent (l : Loc) (c : StatusRespC) :
    Persistent (statusRespSubs (GF := GF) l c) := by
  unfold statusRespSubs; infer_instance

instance statusRespCells_timeless (l : Loc) (c : StatusRespC) :
    Timeless (statusRespCells (GF := GF) l c) := by
  unfold statusRespCells statusRespFields; infer_instance

open Iris.ProofMode in
theorem statusRespCells_agree (l : Loc) (c1 c2 : StatusRespC) :
    statusRespCells (GF := GF) l c1 ⊢ statusRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.version = c2.version ∧ c1.dbSize = c2.dbSize ∧ c1.leader = c2.leader ∧ c1.raftIndex = c2.raftIndex ∧ c1.raftTerm = c2.raftTerm ∧ c1.raftAppliedIndex = c2.raftAppliedIndex ∧ c1.errors = c2.errors ∧ c1.dbSizeInUse = c2.dbSizeInUse ∧ c1.isLearner = c2.isLearner ∧ c1.storageVersion = c2.storageVersion ∧ c1.dbSizeQuota = c2.dbSizeQuota ∧ c1.downgradeInfo = c2.downgradeInfo⌝ := by
  unfold statusRespCells statusRespFields
  iintro ⟨%ph, %pd, %ss, ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13⟩, HS, Hh, Hd⟩ ⟨%ph', %pd', %ss', ⟨H1', H2', H3', H4', H5', H6', H7', H8', H9', H10', H11', H12', H13'⟩, HS', Hh', Hd'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  ihave %e5 := typedPointsto_agree_wand _ _ _ _ _ $$ H5 H5'
  ihave %e6 := typedPointsto_agree_wand _ _ _ _ _ $$ H6 H6'
  ihave %e7 := typedPointsto_agree_wand _ _ _ _ _ $$ H7 H7'
  ihave %e8 := typedPointsto_agree_wand _ _ _ _ _ $$ H8 H8'
  ihave %e9 := typedPointsto_agree_wand _ _ _ _ _ $$ H9 H9'
  ihave %e10 := typedPointsto_agree_wand _ _ _ _ _ $$ H10 H10'
  ihave %e11 := typedPointsto_agree_wand _ _ _ _ _ $$ H11 H11'
  ihave %e12 := typedPointsto_agree_wand _ _ _ _ _ $$ H12 H12'
  ihave %e13 := typedPointsto_agree_wand _ _ _ _ _ $$ H13 H13'
  subst e1 e8 e13
  ihave %eS := ownSlice_agree _ _ _ _ _ $$ HS HS'
  ihave %eh := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %ed := optDowngradeInfoFz_agree _ _ _ $$ Hd Hd'
  ipureintro; exact ⟨eh, e2, e3, e4, e5, e6, e7, eS, e9, e10, e11, e12, ed⟩

theorem statusRespSize_congr (c1 c2 : StatusRespC) (h : c1.header = c2.header ∧ c1.version = c2.version ∧ c1.dbSize = c2.dbSize ∧ c1.leader = c2.leader ∧ c1.raftIndex = c2.raftIndex ∧ c1.raftTerm = c2.raftTerm ∧ c1.raftAppliedIndex = c2.raftAppliedIndex ∧ c1.errors = c2.errors ∧ c1.dbSizeInUse = c2.dbSizeInUse ∧ c1.isLearner = c2.isLearner ∧ c1.storageVersion = c2.storageVersion ∧ c1.dbSizeQuota = c2.dbSizeQuota ∧ c1.downgradeInfo = c2.downgradeInfo)
    (hu : c1.uf = c2.uf) : statusRespSize c1 = statusRespSize c2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  unfold statusRespSize
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hu]

end defs

open Iris.ProofMode in
instance pbLevelCells_statusResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.StatusResponse where
  cells l uf n := iprop(∃ c : StatusRespC, statusRespCells l c ∗ ⌜c.uf = uf ∧ statusRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := statusRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact statusRespSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_statusResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.StatusResponse l uf n =
      iprop(∃ c : StatusRespC, statusRespCells l c ∗ ⌜c.uf = uf ∧ statusRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*StatusResponse` holding exactly `c`.** -/
def statusRespRoC (l : Loc) (c : StatusRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ statusRespSubs l c ∗ pbMsg etcdserverpb.StatusResponse l c.uf ∗ ⌜ufWire statusRespSchema c.uf⌝)

instance statusRespRoC_persistent (l : Loc) (c : StatusRespC) :
    Persistent (statusRespRoC (GF := GF) l c) := by
  unfold statusRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s and `DowngradeInfo`'s if present. -/
def statusRespSubFresh (ph pd : Loc) (c : StatusRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    (match c.downgradeInfo with | none => True | some m => downgradeInfoFresh pd m))

instance statusRespSubFresh_persistent (ph pd : Loc) (c : StatusRespC) :
    Persistent (statusRespSubFresh (GF := GF) ph pd c) := by
  unfold statusRespSubFresh
  rcases c with ⟨_ | _, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, _ | _, u⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbStatusRespC`'s
`PbCodecOk` witness). -/
def statusRespFresh (l : Loc) (c : StatusRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.StatusResponse l c.uf (statusRespSize c) ∗
    ∃ (ph pd : Loc), l.[etcdserverpb.StatusResponse, go!"Header"] ↦□ ph ∗ l.[etcdserverpb.StatusResponse, go!"DowngradeInfo"] ↦□ pd ∗
      statusRespSubFresh ph pd c)

instance statusRespFresh_persistent (l : Loc) (c : StatusRespC) :
    Persistent (statusRespFresh (GF := GF) l c) := by
  unfold statusRespFresh; infer_instance

open Iris.ProofMode in
theorem statusRespRoC_cells (l : Loc) (c : StatusRespC) :
    statusRespRoC (GF := GF) l c ⊢ pbCells etcdserverpb.StatusResponse l c.uf (statusRespSize c) := by
  rw [pbCells_statusResp]
  unfold statusRespRoC statusRespSubs
  iintro ⟨-, ⟨%ph, %pd, %ss, #HF, #HS, #Hh, #Hd⟩, -, -⟩
  iexists c
  isplitl
  · unfold statusRespCells
    iexists ph, pd, ss
    iframe HF HS
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply optDowngradeInfo_fz; iexact Hd
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*StatusResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its frozen
`DowngradeInfo` at `pd`. -/
def statusRespOwnP (l : Loc) (c : StatusRespC) (sc : w32) (ph pd : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.StatusResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.DowngradeInfo' = pd ∧ v.sizeCache' = sc ∧ statusRespVals v c ∧
      ufWire statusRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ optDowngradeInfo pd c.downgradeInfo ∗ (∃ ds, v.Errors' ↦*{ds} c.errors) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*StatusResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def statusRespOwnC (l : Loc) (c : StatusRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph pd : Loc), statusRespOwnP l c sc ph pd)

/-- An owned `*StatusResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def statusRespOwnFresh (l : Loc) (c : StatusRespC) : IProp GF :=
  iprop(∃ (ph pd : Loc), statusRespOwnP l c (cacheStore (statusRespSize c)) ph pd ∗ statusRespSubFresh ph pd c)

/-- Any owned `*StatusResponse`. -/
def statusRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.StatusResponse, l ↦ v)

/-- **A `*StatusResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages, its
`Errors` slice and its unknown fields owned. -/
def statusRespDecSt (l : Loc) (c : StatusRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.StatusResponse,
    l ↦ v ∗ ⌜statusRespVals v c⌝ ∗ optHdrDec v.Header' c.header ∗
    optDowngradeInfoDec v.DowngradeInfo' c.downgradeInfo ∗
    v.Errors' ↦* c.errors ∗ ownSliceCap GoString v.Errors' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem statusRespDecSt_freeze (l : Loc) (c : StatusRespC) (hu : statusRespUfValid c) (E : CoPset) :
    statusRespDecSt (GF := GF) l c ⊢ |={E}=> statusRespOwnC l c := by
  obtain ⟨hu0, hu1, hud⟩ := hu
  unfold statusRespDecSt statusRespOwnC statusRespOwnP
  iintro ⟨%v, Hl, %Hv, Hh, Hd, HE, -, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  ihave Hd' : |={E}=> optDowngradeInfo (GF := GF) v.DowngradeInfo' c.downgradeInfo $$ [Hd]
  · cases hm : c.downgradeInfo with
    | none => simp only [optDowngradeInfoDec, optDowngradeInfo]; iintro; iexact Hd
    | some m =>
      simp only [optDowngradeInfoDec, optDowngradeInfo]
      iapply (downgradeInfoDecSt_freeze _ m (hud m hm) E)
      iexact Hd
  imod Hd' with Hd
  imodintro
  iexists v.sizeCache', v.Header', v.DowngradeInfo', v
  iframe Hl Hh Hd
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, Hv, hu0⟩
  isplitl [HE]
  · iexists (DFrac.own 1); iexact HE
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem statusRespDecSt_any (l : Loc) (c : StatusRespC) :
    statusRespDecSt (GF := GF) l c ⊢ statusRespAny l := by
  unfold statusRespDecSt statusRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s sub-messages merged into `c`'s (allocated empty if
nil), a non-zero scalar, non-empty string or true bool of `src` overwriting `c`'s, `src`'s `errors` and unknown
fields appended. -/
def statusRespMergeC (c src : StatusRespC) : StatusRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.version = [] then c.version else src.version,
   if src.dbSize = 0 then c.dbSize else src.dbSize,
   if src.leader = 0 then c.leader else src.leader,
   if src.raftIndex = 0 then c.raftIndex else src.raftIndex,
   if src.raftTerm = 0 then c.raftTerm else src.raftTerm,
   if src.raftAppliedIndex = 0 then c.raftAppliedIndex else src.raftAppliedIndex,
   c.errors ++ src.errors,
   if src.dbSizeInUse = 0 then c.dbSizeInUse else src.dbSizeInUse,
   src.isLearner || c.isLearner,
   if src.storageVersion = [] then c.storageVersion else src.storageVersion,
   if src.dbSizeQuota = 0 then c.dbSizeQuota else src.dbSizeQuota,
   match src.downgradeInfo with
    | none => c.downgradeInfo
    | some sm => some (downgradeInfoMergeC (c.downgradeInfo.getD downgradeInfoEmpty) sm),
   c.uf ++ src.uf⟩

theorem statusRespMergeC_empty (src : StatusRespC) : statusRespMergeC statusRespEmpty src = src := by
  rcases src with ⟨_ | h, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, _ | m, u⟩ <;>
    simp only [statusRespMergeC, statusRespEmpty, hdrMergeC_empty, downgradeInfoMergeC_empty,
      List.nil_append, Option.getD_none, memberIte0, memberIteNil, Bool.or_false]

/-- **The store of a `StatusResponse`** (`Store.lean`): a present sub-message a pointer to its store, the
`Errors` a fresh slice (`nil` if none). The unknown fields are not stored. -/
def statusRespTree (m : StatusRespC) : VTree :=
  .strct etcdserverpb.StatusResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Version", go.string), (go!"DbSize", go.int64), (go!"Leader", go.uint64), (go!"RaftIndex", go.uint64), (go!"RaftTerm", go.uint64), (go!"RaftAppliedIndex", go.uint64), (go!"Errors", go.GoType.SliceType go.string), (go!"DbSizeInUse", go.int64), (go!"IsLearner", go.bool), (go!"StorageVersion", go.string), (go!"DbSizeQuota", go.int64), (go!"DowngradeInfo", go.GoType.PointerType etcdserverpb.DowngradeInfo.ty)]
    [optHdrTree m.header, .leaf #m.version, .leaf #m.dbSize, .leaf #m.leader, .leaf #m.raftIndex, .leaf #m.raftTerm, .leaf #m.raftAppliedIndex, bytesTree go.string m.errors, .leaf #m.dbSizeInUse, .leaf #m.isLearner, .leaf #m.storageVersion, .leaf #m.dbSizeQuota, optDowngradeInfoTree m.downgradeInfo]

/-- The levels of a `StatusResponse`: its own, its `Header`'s and its `DowngradeInfo`'s if present. -/
def statusRespLevels (c : StatusRespC) : List (FieldSchema × List w8) :=
  (statusRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      (match c.downgradeInfo with | none => [] | some m => [(downgradeInfoSchema, m.uf)]))

theorem statusRespLevels_valid (c : StatusRespC) :
    (∀ p ∈ statusRespLevels c, ufWire p.1 p.2) ↔ statusRespUfValid c := by
  rcases c with ⟨_ | h, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, _ | m, u⟩ <;> simp [statusRespLevels, statusRespUfValid]

open Iris.ProofMode in
theorem statusRespRoC_valid (l : Loc) (c : StatusRespC) :
    statusRespRoC (GF := GF) l c ⊢ ⌜statusRespUfValid c⌝ := by
  unfold statusRespRoC statusRespSubs
  iintro ⟨-, ⟨%ph, %pd, %ss, -, -, Hh, Hd⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %Hd' : ⌜∀ m, c.downgradeInfo = some m → ufWire downgradeInfoSchema m.uf⌝ $$ [Hd]
  · cases hm : c.downgradeInfo with
    | none => ipureintro; intro m e; cases e
    | some m =>
      simp only [optDowngradeInfo]; unfold downgradeInfoRoC
      icases Hd with ⟨-, -, -, %H⟩
      ipureintro; intro m' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1, Hd'⟩

open Iris.ProofMode in
/-- **`StatusResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbStatusRespM : PbModelC GF where
  ty := etcdserverpb.StatusResponse.ty
  M := StatusRespC
  ro l m := iprop(∃ c, statusRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := statusRespStrValid m
  wire m bs := statusRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.StatusResponse))
  dec l m := iprop(∃ c, statusRespOwnC l c ∗ ⌜id c = m⌝)
  C := StatusRespC
  roC := statusRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := statusRespLevels
  size := statusRespSize
  tree := statusRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := statusRespRoC_valid l c $$ H
    ipureintro
    exact (statusRespLevels_valid c).2 Hu
  decC := statusRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`StatusResponse`'s encoder**: `statusRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbStatusRespC : PbTypeC GF where
  data := pbStatusRespM
  encd := { enc := statusRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨statusRespDecodeC_enc c ((statusRespLevels_valid c).1 hu) hm hs, statusRespEnc_length c⟩ }

/-- **`StatusResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbStatusRespO : PbOwned (pbStatusRespC (GF := GF)) where
  ownC := statusRespOwnC
  ownCFresh := statusRespOwnFresh
  anyC := statusRespAny

@[simp] theorem pbEncC_pbStatusRespC (c : StatusRespC) :
    pbEncC (pbStatusRespC (GF := GF)) c = statusRespEnc c := rfl
@[simp] theorem pbStatusRespC_ty :
    (pbStatusRespC (GF := GF)).data.ty = etcdserverpb.StatusResponse.ty := rfl
@[simp] theorem pbStatusRespC_roC : (pbStatusRespC (GF := GF)).data.roC = statusRespRoC := rfl
@[simp] theorem pbStatusRespC_size : (pbStatusRespC (GF := GF)).data.size = statusRespSize := rfl
@[simp] theorem pbStatusRespC_decC (l : Loc) (c : StatusRespC) :
    (pbStatusRespC (GF := GF)).data.decC l c = statusRespOwnC l c := rfl
@[simp] theorem pbStatusRespC_blank (l : Loc) :
    (pbStatusRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.StatusResponse)) := rfl
theorem pbStatusRespC_marshals (c : StatusRespC) :
    (pbStatusRespC (GF := GF)).data.marshals ((pbStatusRespC (GF := GF)).data.modelOf c) ↔
      statusRespStrValid c := .rfl
theorem pbStatusRespC_ufValid (c : StatusRespC) :
    (pbStatusRespC (GF := GF)).data.ufValid c ↔ statusRespUfValid c := statusRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `StatusResponse`** (`ownC`'s intro law, as
`memberAddRespOwnC_intro`): its `Header` and `DowngradeInfo` frozen first. -/
theorem statusRespOwnC_intro (l : Loc) (v : etcdserverpb.StatusResponse) (oh : Option HdrC) (od : Option DowngradeInfoC)
    (ks : List (List w8)) (ds du : DFrac) (uf : List w8) (hu : ufWire statusRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ optDowngradeInfo v.DowngradeInfo' od ∗ v.Errors' ↦*{ds} ks ∗
      v.unknownFields' ↦*{du} uf ⊢
      statusRespOwnC (GF := GF) l
        ⟨oh, v.Version', v.DbSize', v.Leader', v.RaftIndex', v.RaftTerm', v.RaftAppliedIndex', ks, v.DbSizeInUse', v.IsLearner', v.StorageVersion', v.DbSizeQuota', od, uf⟩ := by
  iintro ⟨Hl, Hh, Hd, HE, Hu⟩
  unfold statusRespOwnC statusRespOwnP
  iexists v.sizeCache', v.Header', v.DowngradeInfo', v
  iframe Hl Hh Hd
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hu⟩
  isplitl [HE]
  · iexists ds; iexact HE
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial

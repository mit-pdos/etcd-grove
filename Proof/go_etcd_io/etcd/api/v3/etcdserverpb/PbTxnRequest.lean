/-
**`etcdserverpb.RequestOp` and `etcdserverpb.TxnRequest` as protobuf message types at their wire content,
together** (#37 S4.3 batch E, 2026-12-03): the two types nest each other (`PbTxnRequestWire.lean`), so their
objects are mutually recursive predicates over the content, by structural recursion. Batch C's oneof shape
(`Compare`'s `cmpTUAt`, `notes/decisions.md`, "stage S4.3 batch C") with message members, and
`RangeResponse`'s repeated message field (`PbRangeResponse.lean`), each level's sub-messages frozen.

- **The carrier** (`reqOpFz`, `txnReqFz`, and the levels' cells `reqOpCells`, `txnReqCells`, the instances of
  `PbLevelCells`): a level's visible fields `↦□`, its member's or elements' frozen fields and unknown fields,
  recursively, so that two carriers at one location agree on the size (`fz_agree`): timeless.
- **Frozen** (`reqOpRoC`, `txnReqRoC`): the visible fields `↦□`, the member (through its wrapper's field `↦□`) or
  the elements frozen (`roC` of their types, recursively), the hidden fields in `pbMsg`.
- **The witness** (`reqOpFresh`, `txnReqFresh`): the level's flag and its sub-messages' witnesses.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompare
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestDec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.RequestOp :=
  ⟨etcdserverpb.RequestOp.ty⟩

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.TxnRequest :=
  ⟨etcdserverpb.TxnRequest.ty⟩

section schemas
variable [GooseExts] [GoGlobalContext]

theorem pbSchemaOf_reqOp : pbSchemaOf etcdserverpb.RequestOp.ty = [] := by
  unfold pbSchemaOf etcdserverpb.RequestOp.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_txnReq : pbSchemaOf etcdserverpb.TxnRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.TxnRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_rangeReq : pbSchemaOf etcdserverpb.RangeRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.RangeRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_putReq : pbSchemaOf etcdserverpb.PutRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.PutRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_delRangeReq : pbSchemaOf etcdserverpb.DeleteRangeRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.DeleteRangeRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_cmp : pbSchemaOf etcdserverpb.Compare.ty = [] := by
  unfold pbSchemaOf etcdserverpb.Compare.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

end schemas

namespace EtcdPb

/-! ## The oneof's member types are distinct -/

section tys
variable [GooseExts] [GoGlobalContext]

abbrev reqOpTyR := go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty
abbrev reqOpTyP := go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty
abbrev reqOpTyD := go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty
abbrev reqOpTyT := go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty

theorem reqOpTy_RP : (reqOpTyR = reqOpTyP) = False := by
  unfold reqOpTyR reqOpTyP etcdserverpb.RequestOp_RequestRange.ty etcdserverpb.RequestOp_RequestPut.ty; simp
theorem reqOpTy_RD : (reqOpTyR = reqOpTyD) = False := by
  unfold reqOpTyR reqOpTyD etcdserverpb.RequestOp_RequestRange.ty etcdserverpb.RequestOp_RequestDeleteRange.ty; simp
theorem reqOpTy_RT : (reqOpTyR = reqOpTyT) = False := by
  unfold reqOpTyR reqOpTyT etcdserverpb.RequestOp_RequestRange.ty etcdserverpb.RequestOp_RequestTxn.ty; simp
theorem reqOpTy_PR : (reqOpTyP = reqOpTyR) = False := by
  unfold reqOpTyR reqOpTyP etcdserverpb.RequestOp_RequestRange.ty etcdserverpb.RequestOp_RequestPut.ty; simp
theorem reqOpTy_PD : (reqOpTyP = reqOpTyD) = False := by
  unfold reqOpTyP reqOpTyD etcdserverpb.RequestOp_RequestPut.ty etcdserverpb.RequestOp_RequestDeleteRange.ty; simp
theorem reqOpTy_PT : (reqOpTyP = reqOpTyT) = False := by
  unfold reqOpTyP reqOpTyT etcdserverpb.RequestOp_RequestPut.ty etcdserverpb.RequestOp_RequestTxn.ty; simp
theorem reqOpTy_DR : (reqOpTyD = reqOpTyR) = False := by
  unfold reqOpTyR reqOpTyD etcdserverpb.RequestOp_RequestRange.ty etcdserverpb.RequestOp_RequestDeleteRange.ty; simp
theorem reqOpTy_DP : (reqOpTyD = reqOpTyP) = False := by
  unfold reqOpTyP reqOpTyD etcdserverpb.RequestOp_RequestPut.ty etcdserverpb.RequestOp_RequestDeleteRange.ty; simp
theorem reqOpTy_DT : (reqOpTyD = reqOpTyT) = False := by
  unfold reqOpTyD reqOpTyT etcdserverpb.RequestOp_RequestDeleteRange.ty etcdserverpb.RequestOp_RequestTxn.ty; simp
theorem reqOpTy_TR : (reqOpTyT = reqOpTyR) = False := by
  unfold reqOpTyR reqOpTyT etcdserverpb.RequestOp_RequestRange.ty etcdserverpb.RequestOp_RequestTxn.ty; simp
theorem reqOpTy_TP : (reqOpTyT = reqOpTyP) = False := by
  unfold reqOpTyP reqOpTyT etcdserverpb.RequestOp_RequestPut.ty etcdserverpb.RequestOp_RequestTxn.ty; simp
theorem reqOpTy_TD : (reqOpTyT = reqOpTyD) = False := by
  unfold reqOpTyD reqOpTyT etcdserverpb.RequestOp_RequestDeleteRange.ty etcdserverpb.RequestOp_RequestTxn.ty; simp

end tys

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The carrier -/

/-- **A frozen leaf's fields and unknown fields** (the carrier's view of a member or element). -/
def rangeReqFz (p : Loc) (r : RangeReqC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ rangeReqCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.RangeRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)
def putReqFz (p : Loc) (r : PutReqC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ putReqCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.PutRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)
def delRangeReqFz (p : Loc) (r : DelRangeReqC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ delRangeReqCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.DeleteRangeRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)
def cmpFz (p : Loc) (r : CmpC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ cmpCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.Compare, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)

instance rangeReqFz_persistent (p : Loc) (r : RangeReqC) : Persistent (rangeReqFz (GF := GF) p r) := by
  unfold rangeReqFz; infer_instance
instance putReqFz_persistent (p : Loc) (r : PutReqC) : Persistent (putReqFz (GF := GF) p r) := by
  unfold putReqFz; infer_instance
instance delRangeReqFz_persistent (p : Loc) (r : DelRangeReqC) : Persistent (delRangeReqFz (GF := GF) p r) := by
  unfold delRangeReqFz; infer_instance
instance cmpFz_persistent (p : Loc) (r : CmpC) : Persistent (cmpFz (GF := GF) p r) := by
  unfold cmpFz; infer_instance
instance rangeReqFz_timeless (p : Loc) (r : RangeReqC) : Timeless (rangeReqFz (GF := GF) p r) := by
  unfold rangeReqFz; infer_instance
instance putReqFz_timeless (p : Loc) (r : PutReqC) : Timeless (putReqFz (GF := GF) p r) := by
  unfold putReqFz; infer_instance
instance delRangeReqFz_timeless (p : Loc) (r : DelRangeReqC) : Timeless (delRangeReqFz (GF := GF) p r) := by
  unfold delRangeReqFz; infer_instance
instance cmpFz_timeless (p : Loc) (r : CmpC) : Timeless (cmpFz (GF := GF) p r) := by
  unfold cmpFz; infer_instance

open Iris.ProofMode in
theorem rangeReqFz_agree (p : Loc) (r1 r2 : RangeReqC) :
    rangeReqFz (GF := GF) p r1 ⊢ rangeReqFz p r2 -∗ ⌜rangeReqSize r1 = rangeReqSize r2⌝ := by
  unfold rangeReqFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := rangeReqCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro; exact rangeReqSize_congr r1 r2 h e2

open Iris.ProofMode in
theorem putReqFz_agree (p : Loc) (r1 r2 : PutReqC) :
    putReqFz (GF := GF) p r1 ⊢ putReqFz p r2 -∗ ⌜putReqSize r1 = putReqSize r2⌝ := by
  unfold putReqFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := putReqCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro; exact putReqSize_congr r1 r2 h e2

open Iris.ProofMode in
theorem delRangeReqFz_agree (p : Loc) (r1 r2 : DelRangeReqC) :
    delRangeReqFz (GF := GF) p r1 ⊢ delRangeReqFz p r2 -∗ ⌜delRangeReqSize r1 = delRangeReqSize r2⌝ := by
  unfold delRangeReqFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := delRangeReqCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro; exact delRangeReqSize_congr r1 r2 h e2

open Iris.ProofMode in
theorem cmpFz_agree (p : Loc) (r1 r2 : CmpC) :
    cmpFz (GF := GF) p r1 ⊢ cmpFz p r2 -∗ ⌜cmpSize r1 = cmpSize r2⌝ := by
  unfold cmpFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := cmpCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro; exact cmpSize_congr r1 r2 h e2

mutual
/-- **A frozen `RequestOp`'s carrier view**: its `Request` field, its member's, its unknown fields. -/
def reqOpFz (p : Loc) : ReqOpC → IProp GF
  | ⟨o, uf⟩ => iprop(⌜p ≠ null⌝ ∗ (∃ iv : GoInterface, p.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗
      reqOpUFz iv o) ∗
      ∃ us : GoSlice, p.[etcdserverpb.RequestOp, go!"unknownFields"] ↦□ us ∗ us ↦*□ uf)
/-- **The oneof's member's carrier view**: `nil`, or a non-nil wrapper whose field holds the member. -/
def reqOpUFz (iv : GoInterface) : Option ReqOpU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗ rangeReqFz q r)
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q ∗ putReqFz q r)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗ delRangeReqFz q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ txnReqFz q t)
/-- **A frozen `TxnRequest`'s carrier view**: its three lists' slices and elements, its unknown fields. -/
def txnReqFz (p : Loc) : TxnReqC → IProp GF
  | .mk cs ss fs uf => iprop(⌜p ≠ null⌝ ∗
      ((∃ (s1 : GoSlice) (ps1 : List Loc),
        p.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;cs, cmpFz q c)) ∗
      (∃ (s2 : GoSlice) (ps2 : List Loc),
        p.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsFz ps2 ss) ∗
      (∃ (s3 : GoSlice) (ps3 : List Loc),
        p.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsFz ps3 fs)) ∗
      ∃ us : GoSlice, p.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ uf)
/-- Each element's carrier view. -/
def reqOpsFz : List Loc → List ReqOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(reqOpFz q c ∗ reqOpsFz qs cs)
  | _, _ => iprop(False)
end

/-- **A `RequestOp` level's cells**: its `Request` field frozen, with its member's carrier view. -/
def reqOpCells (l : Loc) (c : ReqOpC) : IProp GF :=
  iprop(∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpUFz iv c.req)

/-- **A `TxnRequest` level's cells**: its three lists frozen, with their elements' carrier views. -/
def txnReqCells (l : Loc) (t : TxnReqC) : IProp GF :=
  iprop((∃ (s1 : GoSlice) (ps1 : List Loc),
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;t.compare, cmpFz q c)) ∗
    (∃ (s2 : GoSlice) (ps2 : List Loc),
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsFz ps2 t.success) ∗
    (∃ (s3 : GoSlice) (ps3 : List Loc),
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsFz ps3 t.failure))

theorem reqOpFz_eq (p : Loc) (c : ReqOpC) :
    reqOpFz (GF := GF) p c = iprop(⌜p ≠ null⌝ ∗ reqOpCells p c ∗
      ∃ us : GoSlice, p.[etcdserverpb.RequestOp, go!"unknownFields"] ↦□ us ∗ us ↦*□ c.uf) := by
  rcases c with ⟨o, uf⟩; rfl

theorem txnReqFz_eq (p : Loc) (t : TxnReqC) :
    txnReqFz (GF := GF) p t = iprop(⌜p ≠ null⌝ ∗ txnReqCells p t ∗
      ∃ us : GoSlice, p.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ t.uf) := by
  rcases t with ⟨cs, ss, fs, uf⟩; rfl


mutual
/-- The carrier views are persistent and timeless (by structural recursion). -/
theorem reqOpFz_props (p : Loc) : ∀ c : ReqOpC,
    Persistent (reqOpFz (GF := GF) p c) ∧ Timeless (reqOpFz (GF := GF) p c)
  | ⟨o, uf⟩ => by
    have h1 : ∀ iv, Persistent (reqOpUFz (GF := GF) iv o) := fun iv => (reqOpUFz_props iv o).1
    have h2 : ∀ iv, Timeless (reqOpUFz (GF := GF) iv o) := fun iv => (reqOpUFz_props iv o).2
    simp only [reqOpFz]; exact ⟨inferInstance, inferInstance⟩
theorem reqOpUFz_props (iv : GoInterface) : ∀ o : Option ReqOpU,
    Persistent (reqOpUFz (GF := GF) iv o) ∧ Timeless (reqOpUFz (GF := GF) iv o)
  | none => by simp only [reqOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.range r) => by simp only [reqOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.put r) => by simp only [reqOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.delRange r) => by simp only [reqOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.txn t) => by
    have h1 : ∀ q, Persistent (txnReqFz (GF := GF) q t) := fun q => (txnReqFz_props q t).1
    have h2 : ∀ q, Timeless (txnReqFz (GF := GF) q t) := fun q => (txnReqFz_props q t).2
    simp only [reqOpUFz]; exact ⟨inferInstance, inferInstance⟩
theorem txnReqFz_props (p : Loc) : ∀ t : TxnReqC,
    Persistent (txnReqFz (GF := GF) p t) ∧ Timeless (txnReqFz (GF := GF) p t)
  | .mk cs ss fs uf => by
    have h1 : ∀ ps, Persistent (reqOpsFz (GF := GF) ps ss) := fun ps => (reqOpsFz_props ps ss).1
    have h2 : ∀ ps, Timeless (reqOpsFz (GF := GF) ps ss) := fun ps => (reqOpsFz_props ps ss).2
    have h3 : ∀ ps, Persistent (reqOpsFz (GF := GF) ps fs) := fun ps => (reqOpsFz_props ps fs).1
    have h4 : ∀ ps, Timeless (reqOpsFz (GF := GF) ps fs) := fun ps => (reqOpsFz_props ps fs).2
    simp only [txnReqFz]; exact ⟨inferInstance, inferInstance⟩
theorem reqOpsFz_props : ∀ (ps : List Loc) (cs : List ReqOpC),
    Persistent (reqOpsFz (GF := GF) ps cs) ∧ Timeless (reqOpsFz (GF := GF) ps cs)
  | [], [] => by simp only [reqOpsFz]; exact ⟨inferInstance, inferInstance⟩
  | q :: qs, c :: cs => by
    have h1 := (reqOpFz_props q c).1
    have h2 := (reqOpFz_props q c).2
    have h3 := (reqOpsFz_props qs cs).1
    have h4 := (reqOpsFz_props qs cs).2
    simp only [reqOpsFz]; exact ⟨inferInstance, inferInstance⟩
  | [], _ :: _ => by simp only [reqOpsFz]; exact ⟨inferInstance, inferInstance⟩
  | _ :: _, [] => by simp only [reqOpsFz]; exact ⟨inferInstance, inferInstance⟩
end

instance reqOpFz_persistent (p : Loc) (c : ReqOpC) : Persistent (reqOpFz (GF := GF) p c) := (reqOpFz_props p c).1
instance reqOpFz_timeless (p : Loc) (c : ReqOpC) : Timeless (reqOpFz (GF := GF) p c) := (reqOpFz_props p c).2
instance reqOpUFz_persistent (iv : GoInterface) (o : Option ReqOpU) : Persistent (reqOpUFz (GF := GF) iv o) :=
  (reqOpUFz_props iv o).1
instance reqOpUFz_timeless (iv : GoInterface) (o : Option ReqOpU) : Timeless (reqOpUFz (GF := GF) iv o) :=
  (reqOpUFz_props iv o).2
instance txnReqFz_persistent (p : Loc) (t : TxnReqC) : Persistent (txnReqFz (GF := GF) p t) := (txnReqFz_props p t).1
instance txnReqFz_timeless (p : Loc) (t : TxnReqC) : Timeless (txnReqFz (GF := GF) p t) := (txnReqFz_props p t).2
instance reqOpsFz_persistent (ps : List Loc) (cs : List ReqOpC) : Persistent (reqOpsFz (GF := GF) ps cs) :=
  (reqOpsFz_props ps cs).1
instance reqOpsFz_timeless (ps : List Loc) (cs : List ReqOpC) : Timeless (reqOpsFz (GF := GF) ps cs) :=
  (reqOpsFz_props ps cs).2

instance reqOpCells_persistent (l : Loc) (c : ReqOpC) : Persistent (reqOpCells (GF := GF) l c) := by
  unfold reqOpCells; infer_instance
instance reqOpCells_timeless (l : Loc) (c : ReqOpC) : Timeless (reqOpCells (GF := GF) l c) := by
  unfold reqOpCells; infer_instance
instance txnReqCells_persistent (l : Loc) (t : TxnReqC) : Persistent (txnReqCells (GF := GF) l t) := by
  unfold txnReqCells; infer_instance
instance txnReqCells_timeless (l : Loc) (t : TxnReqC) : Timeless (txnReqCells (GF := GF) l t) := by
  unfold txnReqCells; infer_instance

include sem in
theorem mkOk_inj {A B : go.GoType} {p q : Loc} (h : interface.mkOk A #p = interface.mkOk B #q) :
    A = B ∧ p = q := by
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h
  exact ⟨h.1, go.intoVal_inj h.2⟩

open Iris.ProofMode in
theorem cmpsFz_agree (ps : List Loc) : ∀ cs1 cs2 : List CmpC,
    ([∗list] q;c ∈ ps;cs1, cmpFz (GF := GF) q c) ⊢ ([∗list] q;c ∈ ps;cs2, cmpFz q c) -∗
      ⌜(cs1.map fun c => msgLen (cmpSize c)).sum = (cs2.map fun c => msgLen (cmpSize c)).sum⌝ := by
  induction ps with
  | nil =>
    intro cs1 cs2
    iintro H1 H2
    ihave %h1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
    ihave %h2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
    ipureintro; rw [h1, h2]
  | cons p ps ih =>
    intro cs1 cs2
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%c1, %cs1', %e1, A1, B1⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%c2, %cs2', %e2, A2, B2⟩
    subst e1 e2
    ihave %a := cmpFz_agree p c1 c2 $$ A1 A2
    ihave %b := ih cs1' cs2' $$ B1 B2
    ipureintro; simp [a, b]

macro "reqOp_ty_absurd" h:ident : tactic =>
  `(tactic| (exfalso; simp only [reqOpTy_RP, reqOpTy_RD, reqOpTy_RT, reqOpTy_PR, reqOpTy_PD, reqOpTy_PT,
      reqOpTy_DR, reqOpTy_DP, reqOpTy_DT, reqOpTy_TR, reqOpTy_TP, reqOpTy_TD] at $h:ident))

open Iris.ProofMode

mutual
/-- **Two carrier views of a `RequestOp` at one location agree on its size** (by structural recursion). -/
theorem reqOpFz_agree (p : Loc) : ∀ c1 c2 : ReqOpC,
    reqOpFz (GF := GF) p c1 ⊢ reqOpFz p c2 -∗ ⌜reqOpSize c1 = reqOpSize c2⌝
  | ⟨o1, u1⟩, ⟨o2, u2⟩ => by
    simp only [reqOpFz]
    iintro ⟨-, ⟨%iv1, HR1, HO1⟩, %us1, HU1, HB1⟩ ⟨-, ⟨%iv2, HR2, HO2⟩, %us2, HU2, HB2⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HR1 HR2
    subst e
    ihave %a := reqOpUFz_agree iv1 o1 o2 $$ HO1 HO2
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
    subst e
    ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
    ipureintro
    rw [reqOpSize_eq, reqOpSize_eq]
    simp only at a e2 ⊢
    rw [a, e2]
/-- Two carrier views of the oneof agree on the member's size. -/
theorem reqOpUFz_agree (iv : GoInterface) : ∀ o1 o2 : Option ReqOpU,
    reqOpUFz (GF := GF) iv o1 ⊢ reqOpUFz iv o2 -∗ ⌜reqOpUSize o1 = reqOpUSize o2⌝
  | none, none => by simp only [reqOpUFz]; iintro _ _; ipureintro; simp
  | none, some (.range _) => by
    simp only [reqOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | none, some (.put _) => by
    simp only [reqOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | none, some (.delRange _) => by
    simp only [reqOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | none, some (.txn _) => by
    simp only [reqOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | some (.range _), none => by
    simp only [reqOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.put _), none => by
    simp only [reqOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.delRange _), none => by
    simp only [reqOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.txn _), none => by
    simp only [reqOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.range r1), some (.range r2) => by
    simp only [reqOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := rangeReqFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [reqOpUSize, a]
  | some (.put r1), some (.put r2) => by
    simp only [reqOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := putReqFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [reqOpUSize, a]
  | some (.delRange r1), some (.delRange r2) => by
    simp only [reqOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := delRangeReqFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [reqOpUSize, a]
  | some (.txn t1), some (.txn t2) => by
    simp only [reqOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := txnReqFz_agree q1 t1 t2 $$ HQ1 HQ2
    ipureintro; simp [reqOpUSize, a]
  | some (.range _), some (.put _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.range _), some (.delRange _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.range _), some (.txn _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.put _), some (.range _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.put _), some (.delRange _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.put _), some (.txn _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.delRange _), some (.range _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.delRange _), some (.put _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.delRange _), some (.txn _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.txn _), some (.range _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.txn _), some (.put _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
  | some (.txn _), some (.delRange _) => by
    simp only [reqOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); reqOp_ty_absurd hT
/-- Two carrier views of a `TxnRequest` at one location agree on its size. -/
theorem txnReqFz_agree (p : Loc) : ∀ t1 t2 : TxnReqC,
    txnReqFz (GF := GF) p t1 ⊢ txnReqFz p t2 -∗ ⌜txnReqSize t1 = txnReqSize t2⌝
  | .mk cs1 ss1 fs1 u1, .mk cs2 ss2 fs2 u2 => by
    simp only [txnReqFz]
    iintro ⟨-, ⟨⟨%s1, %ps1, A1, A2, A3⟩, ⟨%s2, %ps2, B1, B2, B3⟩, ⟨%s3, %ps3, C1, C2, C3⟩⟩, %us1, HU1, HB1⟩
      ⟨-, ⟨⟨%s1', %ps1', A1', A2', A3'⟩, ⟨%s2', %ps2', B1', B2', B3'⟩, ⟨%s3', %ps3', C1', C2', C3'⟩⟩, %us2, HU2, HB2⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ B1 B1'
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 C1'
    subst e1 e2 e3
    ihave %f1 := ownSlice_agree _ _ _ _ _ $$ A2 A2'
    ihave %f2 := ownSlice_agree _ _ _ _ _ $$ B2 B2'
    ihave %f3 := ownSlice_agree _ _ _ _ _ $$ C2 C2'
    subst f1 f2 f3
    ihave %a1 := cmpsFz_agree ps1 cs1 cs2 $$ A3 A3'
    ihave %a2 := reqOpsFz_agree ps2 ss1 ss2 $$ B3 B3'
    ihave %a3 := reqOpsFz_agree ps3 fs1 fs2 $$ C3 C3'
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
    subst e
    ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
    ipureintro
    simp only [txnReqSize]
    rw [a1, a2, a3, e4]
/-- Two carrier views of a list of `RequestOp`s at the same locations agree on the list's size. -/
theorem reqOpsFz_agree : ∀ (ps : List Loc) (cs1 cs2 : List ReqOpC),
    reqOpsFz (GF := GF) ps cs1 ⊢ reqOpsFz ps cs2 -∗ ⌜reqOpsSize cs1 = reqOpsSize cs2⌝
  | [], [], [] => by iintro _ _; ipureintro; rfl
  | [], [], _ :: _ => by simp only [reqOpsFz]; iintro _ H; iexfalso; iexact H
  | [], _ :: _, _ => by simp only [reqOpsFz]; iintro H; iexfalso; iexact H
  | _ :: _, [], _ => by simp only [reqOpsFz]; iintro H; iexfalso; iexact H
  | _ :: _, _ :: _, [] => by simp only [reqOpsFz]; iintro _ H; iexfalso; iexact H
  | q :: qs, c1 :: cs1, c2 :: cs2 => by
    simp only [reqOpsFz]
    iintro ⟨A1, B1⟩ ⟨A2, B2⟩
    ihave %a := reqOpFz_agree q c1 c2 $$ A1 A2
    ihave %b := reqOpsFz_agree qs cs1 cs2 $$ B1 B2
    ipureintro; simp [reqOpsSize, a, b]
end

end defs

open Iris.ProofMode in
/-- **`RequestOp`'s carrier**: its `Request` field frozen with its member's carrier view, at a content of
size `n` with unknown fields `uf`. -/
instance pbLevelCells_reqOp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.RequestOp where
  cells l uf n := iprop(∃ c : ReqOpC, reqOpCells l c ∗ ⌜c.uf = uf ∧ reqOpSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    unfold reqOpCells
    iintro ⟨%c1, ⟨%iv1, H1, U1⟩, %h1⟩ ⟨%c2, ⟨%iv2, H2, U2⟩, %h2⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    subst e
    ihave %a := reqOpUFz_agree iv1 c1.req c2.req $$ U1 U2
    ipureintro
    rw [← h1.2, ← h2.2, reqOpSize_eq, reqOpSize_eq, a, h1.1, h2.1]

open Iris.ProofMode in
/-- **`TxnRequest`'s carrier**: its three lists frozen with their elements' carrier views. -/
instance pbLevelCells_txnReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.TxnRequest where
  cells l uf n := iprop(∃ t : TxnReqC, txnReqCells l t ∗ ⌜t.uf = uf ∧ txnReqSize t = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    unfold txnReqCells
    iintro ⟨%t1, ⟨⟨%s1, %ps1, A1, A2, A3⟩, ⟨%s2, %ps2, B1, B2, B3⟩, ⟨%s3, %ps3, C1, C2, C3⟩⟩, %h1⟩
      ⟨%t2, ⟨⟨%s1', %ps1', A1', A2', A3'⟩, ⟨%s2', %ps2', B1', B2', B3'⟩, ⟨%s3', %ps3', C1', C2', C3'⟩⟩, %h2⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ B1 B1'
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 C1'
    subst e1 e2 e3
    ihave %f1 := ownSlice_agree _ _ _ _ _ $$ A2 A2'
    ihave %f2 := ownSlice_agree _ _ _ _ _ $$ B2 B2'
    ihave %f3 := ownSlice_agree _ _ _ _ _ $$ C2 C2'
    subst f1 f2 f3
    ihave %a1 := cmpsFz_agree ps1 _ _ $$ A3 A3'
    ihave %a2 := reqOpsFz_agree ps2 _ _ $$ B3 B3'
    ihave %a3 := reqOpsFz_agree ps3 _ _ $$ C3 C3'
    ipureintro
    rw [← h1.2, ← h2.2, txnReqSize_eq, txnReqSize_eq, a1, a2, a3, h1.1, h2.1]

theorem pbCells_reqOp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.RequestOp l uf n =
      iprop(∃ c : ReqOpC, reqOpCells l c ∗ ⌜c.uf = uf ∧ reqOpSize c = n⌝) := rfl

theorem pbCells_txnReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.TxnRequest l uf n =
      iprop(∃ t : TxnReqC, txnReqCells l t ∗ ⌜t.uf = uf ∧ txnReqSize t = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The frozen objects -/

mutual
/-- **A frozen `*RequestOp` holding exactly `c`**: its `Request` field frozen at its member (frozen), its
hidden fields in `pbMsg`. -/
def reqOpRoC (l : Loc) : ReqOpC → IProp GF
  | ⟨o, uf⟩ => iprop(⌜l ≠ null⌝ ∗ (∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗
      reqOpURo iv o) ∗ pbMsg etcdserverpb.RequestOp l uf ∗ ⌜ufWire reqOpSchema uf⌝)
/-- **The oneof frozen at its member**: `nil`, or a non-nil wrapper whose field `↦□` a frozen member. -/
def reqOpURo (iv : GoInterface) : Option ReqOpU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗ rangeReqRoC q r)
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q ∗ putReqRoC q r)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗ delRangeReqRoC q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ txnReqRoC q t)
/-- **A frozen `*TxnRequest` holding exactly `t`**: its three lists frozen at their (frozen) elements, its
hidden fields in `pbMsg`. -/
def txnReqRoC (l : Loc) : TxnReqC → IProp GF
  | .mk cs ss fs uf => iprop(⌜l ≠ null⌝ ∗
      ((∃ (s1 : GoSlice) (ps1 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;cs, cmpRoC q c)) ∗
      (∃ (s2 : GoSlice) (ps2 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsRoC ps2 ss) ∗
      (∃ (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsRoC ps3 fs)) ∗
      pbMsg etcdserverpb.TxnRequest l uf ∗ ⌜ufWire txnReqSchema uf⌝)
/-- Each element frozen. -/
def reqOpsRoC : List Loc → List ReqOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(reqOpRoC q c ∗ reqOpsRoC qs cs)
  | _, _ => iprop(False)
end

/-- A frozen `RequestOp`'s `Request` field at its frozen member. -/
def reqOpSubs (l : Loc) (c : ReqOpC) : IProp GF :=
  iprop(∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpURo iv c.req)

/-- A frozen `TxnRequest`'s lists at their frozen elements. -/
def txnReqSubs (l : Loc) (t : TxnReqC) : IProp GF :=
  iprop((∃ (s1 : GoSlice) (ps1 : List Loc),
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;t.compare, cmpRoC q c)) ∗
    (∃ (s2 : GoSlice) (ps2 : List Loc),
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsRoC ps2 t.success) ∗
    (∃ (s3 : GoSlice) (ps3 : List Loc),
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsRoC ps3 t.failure))

theorem reqOpRoC_eq (l : Loc) (c : ReqOpC) :
    reqOpRoC (GF := GF) l c = iprop(⌜l ≠ null⌝ ∗ reqOpSubs l c ∗ pbMsg etcdserverpb.RequestOp l c.uf ∗
      ⌜ufWire reqOpSchema c.uf⌝) := by
  rcases c with ⟨o, uf⟩; rfl

theorem txnReqRoC_eq (l : Loc) (t : TxnReqC) :
    txnReqRoC (GF := GF) l t = iprop(⌜l ≠ null⌝ ∗ txnReqSubs l t ∗ pbMsg etcdserverpb.TxnRequest l t.uf ∗
      ⌜ufWire txnReqSchema t.uf⌝) := by
  rcases t with ⟨cs, ss, fs, uf⟩; rfl

mutual
theorem reqOpRoC_pers (l : Loc) : ∀ c : ReqOpC, Persistent (reqOpRoC (GF := GF) l c)
  | ⟨o, uf⟩ => by
    have h1 : ∀ iv, Persistent (reqOpURo (GF := GF) iv o) := fun iv => reqOpURo_pers iv o
    simp only [reqOpRoC]; infer_instance
theorem reqOpURo_pers (iv : GoInterface) : ∀ o : Option ReqOpU, Persistent (reqOpURo (GF := GF) iv o)
  | none => by simp only [reqOpURo]; infer_instance
  | some (.range r) => by simp only [reqOpURo]; infer_instance
  | some (.put r) => by simp only [reqOpURo]; infer_instance
  | some (.delRange r) => by simp only [reqOpURo]; infer_instance
  | some (.txn t) => by
    have h1 : ∀ q, Persistent (txnReqRoC (GF := GF) q t) := fun q => txnReqRoC_pers q t
    simp only [reqOpURo]; infer_instance
theorem txnReqRoC_pers (l : Loc) : ∀ t : TxnReqC, Persistent (txnReqRoC (GF := GF) l t)
  | .mk cs ss fs uf => by
    have h1 : ∀ ps, Persistent (reqOpsRoC (GF := GF) ps ss) := fun ps => reqOpsRoC_pers ps ss
    have h2 : ∀ ps, Persistent (reqOpsRoC (GF := GF) ps fs) := fun ps => reqOpsRoC_pers ps fs
    simp only [txnReqRoC]; infer_instance
theorem reqOpsRoC_pers : ∀ (ps : List Loc) (cs : List ReqOpC), Persistent (reqOpsRoC (GF := GF) ps cs)
  | [], [] => by simp only [reqOpsRoC]; infer_instance
  | q :: qs, c :: cs => by
    have h1 := reqOpRoC_pers q c
    have h2 := reqOpsRoC_pers qs cs
    simp only [reqOpsRoC]; infer_instance
  | [], _ :: _ => by simp only [reqOpsRoC]; infer_instance
  | _ :: _, [] => by simp only [reqOpsRoC]; infer_instance
end

instance reqOpRoC_persistent (l : Loc) (c : ReqOpC) : Persistent (reqOpRoC (GF := GF) l c) := reqOpRoC_pers l c
instance reqOpURo_persistent (iv : GoInterface) (o : Option ReqOpU) : Persistent (reqOpURo (GF := GF) iv o) :=
  reqOpURo_pers iv o
instance txnReqRoC_persistent (l : Loc) (t : TxnReqC) : Persistent (txnReqRoC (GF := GF) l t) := txnReqRoC_pers l t
instance reqOpsRoC_persistent (ps : List Loc) (cs : List ReqOpC) : Persistent (reqOpsRoC (GF := GF) ps cs) :=
  reqOpsRoC_pers ps cs
instance reqOpSubs_persistent (l : Loc) (c : ReqOpC) : Persistent (reqOpSubs (GF := GF) l c) := by
  unfold reqOpSubs; infer_instance
instance txnReqSubs_persistent (l : Loc) (t : TxnReqC) : Persistent (txnReqSubs (GF := GF) l t) := by
  unfold txnReqSubs; infer_instance

/-! ### A frozen object's carrier view and validity -/

theorem rangeReqRoC_fz (q : Loc) (r : RangeReqC) : rangeReqRoC (GF := GF) q r ⊢ rangeReqFz q r := by
  unfold rangeReqRoC rangeReqFz pbMsg
  iintro ⟨%h, #Hc, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  iframe Hc; iexists us; iframe HU HB
theorem putReqRoC_fz (q : Loc) (r : PutReqC) : putReqRoC (GF := GF) q r ⊢ putReqFz q r := by
  unfold putReqRoC putReqFz pbMsg
  iintro ⟨%h, #Hc, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  iframe Hc; iexists us; iframe HU HB
theorem delRangeReqRoC_fz (q : Loc) (r : DelRangeReqC) : delRangeReqRoC (GF := GF) q r ⊢ delRangeReqFz q r := by
  unfold delRangeReqRoC delRangeReqFz pbMsg
  iintro ⟨%h, #Hc, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  iframe Hc; iexists us; iframe HU HB
theorem cmpRoC_fz (q : Loc) (r : CmpC) : cmpRoC (GF := GF) q r ⊢ cmpFz q r := by
  unfold cmpRoC cmpFz pbMsg
  iintro ⟨%h, #Hc, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  iframe Hc; iexists us; iframe HU HB

theorem cmpsRoC_fz (ps : List Loc) (cs : List CmpC) :
    ([∗list] q;c ∈ ps;cs, cmpRoC (GF := GF) q c) ⊢ [∗list] q;c ∈ ps;cs, cmpFz q c := by
  apply BigSepL2.bigSepL2_mono
  intro _ q c _ _
  exact cmpRoC_fz q c

mutual
/-- **A frozen object's carrier view** (by structural recursion). -/
theorem reqOpRoC_fz (l : Loc) : ∀ c : ReqOpC, reqOpRoC (GF := GF) l c ⊢ reqOpFz l c
  | ⟨o, uf⟩ => by
    simp only [reqOpRoC, reqOpFz]
    iintro ⟨%h, ⟨%iv, #HR, #HO⟩, #Hpb, -⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HB⟩, -⟩
    isplitr; · ipureintro; exact h
    isplitl
    · iexists iv; iframe HR; iapply reqOpURo_fz iv o; iexact HO
    iexists us; iframe HU HB
theorem reqOpURo_fz (iv : GoInterface) : ∀ o : Option ReqOpU, reqOpURo (GF := GF) iv o ⊢ reqOpUFz iv o
  | none => by simp only [reqOpURo, reqOpUFz]; exact .rfl
  | some (.range r) => by
    simp only [reqOpURo, reqOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply rangeReqRoC_fz; iexact HQ
  | some (.put r) => by
    simp only [reqOpURo, reqOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply putReqRoC_fz; iexact HQ
  | some (.delRange r) => by
    simp only [reqOpURo, reqOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply delRangeReqRoC_fz; iexact HQ
  | some (.txn t) => by
    simp only [reqOpURo, reqOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply txnReqRoC_fz q t; iexact HQ
theorem txnReqRoC_fz (l : Loc) : ∀ t : TxnReqC, txnReqRoC (GF := GF) l t ⊢ txnReqFz l t
  | .mk cs ss fs uf => by
    simp only [txnReqRoC, txnReqFz]
    iintro ⟨%h, ⟨⟨%s1, %ps1, #A1, #A2, #A3⟩, ⟨%s2, %ps2, #B1, #B2, #B3⟩, ⟨%s3, %ps3, #C1, #C2, #C3⟩⟩, #Hpb, -⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HB⟩, -⟩
    isplitr; · ipureintro; exact h
    isplitl
    · isplitl
      · iexists s1, ps1; iframe A1 A2; iapply cmpsRoC_fz; iexact A3
      isplitl
      · iexists s2, ps2; iframe B1 B2; iapply reqOpsRoC_fz ps2 ss; iexact B3
      · iexists s3, ps3; iframe C1 C2; iapply reqOpsRoC_fz ps3 fs; iexact C3
    iexists us; iframe HU HB
theorem reqOpsRoC_fz : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsRoC (GF := GF) ps cs ⊢ reqOpsFz ps cs
  | [], [] => by simp only [reqOpsRoC, reqOpsFz]; exact .rfl
  | q :: qs, c :: cs => by
    simp only [reqOpsRoC, reqOpsFz]
    iintro ⟨#A, #B⟩
    isplitl
    · iapply reqOpRoC_fz q c; iexact A
    · iapply reqOpsRoC_fz qs cs; iexact B
  | [], _ :: _ => by simp only [reqOpsRoC, reqOpsFz]; exact .rfl
  | _ :: _, [] => by simp only [reqOpsRoC, reqOpsFz]; exact .rfl
end

/-- A frozen `RequestOp`'s visible fields are its carrier at its size. -/
theorem reqOpRoC_cells (l : Loc) (c : ReqOpC) :
    reqOpRoC (GF := GF) l c ⊢ pbCells etcdserverpb.RequestOp l c.uf (reqOpSize c) := by
  rw [pbCells_reqOp]
  iintro #H
  ihave #Hf := reqOpRoC_fz l c $$ H
  rw [reqOpFz_eq]
  icases Hf with ⟨-, #Hc, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- A frozen `TxnRequest`'s visible fields are its carrier at its size. -/
theorem txnReqRoC_cells (l : Loc) (t : TxnReqC) :
    txnReqRoC (GF := GF) l t ⊢ pbCells etcdserverpb.TxnRequest l t.uf (txnReqSize t) := by
  rw [pbCells_txnReq]
  iintro #H
  ihave #Hf := txnReqRoC_fz l t $$ H
  rw [txnReqFz_eq]
  icases Hf with ⟨-, #Hc, -⟩
  iexists t
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-! ## A decoded leaf, frozen -/

/-- **A decoded `RangeRequest` frozen, its empty `bytes` fields `nil`** (`rangeReqBytesNil`; for the sub-message
decoders of `TxnRequest`'s and `InternalRaftRequest`'s). -/
theorem rangeReqDecSt_freezeNil (l : Loc) (c : RangeReqC) (hu : ufWire rangeReqSchema c.uf) (E : CoPset) :
    rangeReqDecSt (GF := GF) l c ⊢ |={E}=> rangeReqRoC l c ∗ rangeReqBytesNil l c := by
  unfold rangeReqDecSt rangeReqRoC rangeReqCells rangeReqFields rangeReqBytesNil bytesNilOwn
  iintro ⟨%v, Hl, ⟨Hk, %Hn1⟩, ⟨Hv, %Hn2⟩, %Hvs, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, rs, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, us, sc⟩
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := Hvs
  simp only at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Hn1 Hn2 ⊢
  subst h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Limit with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Revision with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortOrder with #H5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortTarget with #H6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Serializable with #H7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ KeysOnly with #H8
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CountOnly with #H9
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinModRevision with #H10
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxModRevision with #H11
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinCreateRevision with #H12
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxCreateRevision with #H13
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod pbMsg_alloc etcdserverpb.RangeRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.RangeRequest.ty) c.uf
        rw [pbSchemaOf_rangeReq]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ks, rs
      iframe Hk Hv H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
    iframe Hpb
    ipureintro; exact hu
  iexists ks, rs
  iframe H1 H2
  ipureintro; exact ⟨Hn1, Hn2⟩

theorem rangeReqDecSt_freeze (l : Loc) (c : RangeReqC) (hu : ufWire rangeReqSchema c.uf) (E : CoPset) :
    rangeReqDecSt (GF := GF) l c ⊢ |={E}=> rangeReqRoC l c := by
  iintro H
  imod rangeReqDecSt_freezeNil l c hu E $$ H with ⟨H, -⟩
  imodintro
  iexact H

theorem putReqDecSt_freeze (l : Loc) (c : PutReqC) (hu : ufWire putReqSchema c.uf) (E : CoPset) :
    putReqDecSt (GF := GF) l c ⊢ |={E}=> putReqRoC l c := by
  unfold putReqDecSt putReqRoC putReqCells putReqFields
  iintro ⟨%v, Hl, Hk, Hv, %Hvs, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, vs, a3, a4, a5, a6, us, sc⟩
  obtain ⟨h3, h4, h5, h6⟩ := Hvs
  simp only at h3 h4 h5 h6 ⊢
  subst h3 h4 h5 h6
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Value with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Lease with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ IgnoreValue with #H5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ IgnoreLease with #H6
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod pbMsg_alloc etcdserverpb.PutRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.PutRequest.ty) c.uf
        rw [pbSchemaOf_putReq]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ks, vs
    iframe Hk Hv H1 H2 H3 H4 H5 H6
  iframe Hpb
  ipureintro; exact hu

/-- **A decoded `DeleteRangeRequest` frozen, its empty `bytes` fields `nil`** (`delRangeReqBytesNil`; for the
sub-message decoders of `TxnRequest`'s and `InternalRaftRequest`'s). -/
theorem delRangeReqDecSt_freezeNil (l : Loc) (c : DelRangeReqC) (hu : ufWire delRangeReqSchema c.uf) (E : CoPset) :
    delRangeReqDecSt (GF := GF) l c ⊢ |={E}=> delRangeReqRoC l c ∗ delRangeReqBytesNil l c := by
  unfold delRangeReqDecSt delRangeReqRoC delRangeReqCells delRangeReqFields delRangeReqBytesNil bytesNilOwn
  iintro ⟨%v, Hl, ⟨Hk, %Hn1⟩, ⟨Hv, %Hn2⟩, %Hvs, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, rs, a3, us, sc⟩
  simp only at Hvs Hn1 Hn2 ⊢
  subst Hvs
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #H3
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod pbMsg_alloc etcdserverpb.DeleteRangeRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.DeleteRangeRequest.ty) c.uf
        rw [pbSchemaOf_delRangeReq]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ks, rs
      iframe Hk Hv H1 H2 H3
    iframe Hpb
    ipureintro; exact hu
  iexists ks, rs
  iframe H1 H2
  ipureintro; exact ⟨Hn1, Hn2⟩

theorem delRangeReqDecSt_freeze (l : Loc) (c : DelRangeReqC) (hu : ufWire delRangeReqSchema c.uf) (E : CoPset) :
    delRangeReqDecSt (GF := GF) l c ⊢ |={E}=> delRangeReqRoC l c := by
  iintro H
  imod delRangeReqDecSt_freezeNil l c hu E $$ H with ⟨H, -⟩
  imodintro
  iexact H

/-- The oneof of a decoded `Compare`, frozen. -/
theorem cmpTUAt_persist (iv : GoInterface) (t : Option CmpTU) :
    cmpTUAt (GF := GF) iv (DFrac.own 1) (DFrac.own 1) t ⊢ |==> cmpTUAt iv DFrac.discard DFrac.discard t := by
  rcases t with _ | (v | v | v | bs | v) <;> unfold cmpTUAt
  · iintro H; imodintro; iexact H
  all_goals first
    | (iintro ⟨%p, %h, H⟩
       imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H with #H
       imodintro; iexists p; iframe H; ipureintro; exact h)
    | (iintro ⟨%p, %sv, %h, H, HB⟩
       imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H with #H
       imod ownSlice_persist _ _ _ $$ HB with #HB
       imodintro; iexists p, sv; iframe H HB; ipureintro; exact h)

/-- **A decoded `Compare` frozen, its empty `bytes` fields `nil`** (`cmpBytesNil`; for the sub-message decoders of
`TxnRequest`'s). -/
theorem cmpDecSt_freezeNil (l : Loc) (c : CmpC) (hu : ufWire cmpSchema c.uf) (E : CoPset) :
    cmpDecSt (GF := GF) l c ⊢ |={E}=> cmpRoC l c ∗ cmpBytesNil l c := by
  unfold cmpDecSt cmpRoC cmpCells cmpFields cmpBytesNil bytesNilOwn
  iintro ⟨%v, Hl, ⟨Hk, %Hn1⟩, ⟨Hr, %Hn2⟩, %Hvs, HT, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, ks, tu, rs, us, sc⟩
  obtain ⟨h1, h2⟩ := Hvs
  simp only at h1 h2 Hn1 Hn2 ⊢
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Result with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Target with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TargetUnion with #H5
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod cmpTUAt_persist _ _ $$ HT with #HT
  imod pbMsg_alloc etcdserverpb.Compare l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.Compare.ty) c.uf
        rw [pbSchemaOf_cmp]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ks, rs, tu
      iframe Hk Hr HT H1 H2 H3 H4 H5
    iframe Hpb
    ipureintro; exact hu
  iexists ks, rs
  iframe H3 H4
  ipureintro; exact ⟨Hn1, Hn2⟩

theorem cmpDecSt_freeze (l : Loc) (c : CmpC) (hu : ufWire cmpSchema c.uf) (E : CoPset) :
    cmpDecSt (GF := GF) l c ⊢ |={E}=> cmpRoC l c := by
  iintro H
  imod cmpDecSt_freezeNil l c hu E $$ H with ⟨H, -⟩
  imodintro
  iexact H

end defs2

end EtcdPb
end EtcdGrove
end Perennial

/-
**`etcdserverpb.ResponseOp` and `etcdserverpb.TxnResponse` as protobuf message types at their wire content,
together** (#37 S4.3 batch E, 2026-12-03): the two types nest each other (`PbTxnResponseWire.lean`), so their
objects are mutually recursive predicates over the content, by structural recursion, as `RequestOp`'s and
`TxnRequest`'s (`PbTxnRequest.lean`). `TxnResponse`'s header is `RangeResponse`'s (`optHdr`), its flag a frozen
`bool`, its operations a repeated message field.

- **The carrier** (`respOpFz`, `txnRespFz`, and the levels' cells `respOpCells`, `txnRespCells`, the instances
  of `PbLevelCells`): a level's visible fields `↦□`, its member's or elements' frozen fields and unknown fields,
  recursively (a leaf member's view is its `…Cells`, which holds its frozen sub-messages' fields), so that two
  carriers at one location agree on the size (`fz_agree`): timeless.
- **Frozen** (`respOpRoC`, `txnRespRoC`): the visible fields `↦□`, the member (through its wrapper's field `↦□`)
  or the header and the elements frozen (`roC` of their types, recursively), the hidden fields in `pbMsg`.
- **A decoded leaf, frozen** (`rangeRespDecSt_freezeRo`, ...): its sub-messages frozen, then itself
  (`pbMsg_alloc`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.ResponseOp :=
  ⟨etcdserverpb.ResponseOp.ty⟩

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.TxnResponse :=
  ⟨etcdserverpb.TxnResponse.ty⟩

section schemas
variable [GooseExts] [GoGlobalContext]

theorem pbSchemaOf_respOp : pbSchemaOf etcdserverpb.ResponseOp.ty = [] := by
  unfold pbSchemaOf etcdserverpb.ResponseOp.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_txnResp : pbSchemaOf etcdserverpb.TxnResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.TxnResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

abbrev respOpTyR := go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty
abbrev respOpTyP := go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty
abbrev respOpTyD := go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty
abbrev respOpTyT := go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty

theorem respOpTy_RP : (respOpTyR = respOpTyP) = False := by
  unfold respOpTyR respOpTyP etcdserverpb.ResponseOp_ResponseRange.ty etcdserverpb.ResponseOp_ResponsePut.ty; simp
theorem respOpTy_RD : (respOpTyR = respOpTyD) = False := by
  unfold respOpTyR respOpTyD etcdserverpb.ResponseOp_ResponseRange.ty etcdserverpb.ResponseOp_ResponseDeleteRange.ty; simp
theorem respOpTy_RT : (respOpTyR = respOpTyT) = False := by
  unfold respOpTyR respOpTyT etcdserverpb.ResponseOp_ResponseRange.ty etcdserverpb.ResponseOp_ResponseTxn.ty; simp
theorem respOpTy_PR : (respOpTyP = respOpTyR) = False := by
  unfold respOpTyR respOpTyP etcdserverpb.ResponseOp_ResponseRange.ty etcdserverpb.ResponseOp_ResponsePut.ty; simp
theorem respOpTy_PD : (respOpTyP = respOpTyD) = False := by
  unfold respOpTyP respOpTyD etcdserverpb.ResponseOp_ResponsePut.ty etcdserverpb.ResponseOp_ResponseDeleteRange.ty; simp
theorem respOpTy_PT : (respOpTyP = respOpTyT) = False := by
  unfold respOpTyP respOpTyT etcdserverpb.ResponseOp_ResponsePut.ty etcdserverpb.ResponseOp_ResponseTxn.ty; simp
theorem respOpTy_DR : (respOpTyD = respOpTyR) = False := by
  unfold respOpTyR respOpTyD etcdserverpb.ResponseOp_ResponseRange.ty etcdserverpb.ResponseOp_ResponseDeleteRange.ty; simp
theorem respOpTy_DP : (respOpTyD = respOpTyP) = False := by
  unfold respOpTyP respOpTyD etcdserverpb.ResponseOp_ResponsePut.ty etcdserverpb.ResponseOp_ResponseDeleteRange.ty; simp
theorem respOpTy_DT : (respOpTyD = respOpTyT) = False := by
  unfold respOpTyD respOpTyT etcdserverpb.ResponseOp_ResponseDeleteRange.ty etcdserverpb.ResponseOp_ResponseTxn.ty; simp
theorem respOpTy_TR : (respOpTyT = respOpTyR) = False := by
  unfold respOpTyR respOpTyT etcdserverpb.ResponseOp_ResponseRange.ty etcdserverpb.ResponseOp_ResponseTxn.ty; simp
theorem respOpTy_TP : (respOpTyT = respOpTyP) = False := by
  unfold respOpTyP respOpTyT etcdserverpb.ResponseOp_ResponsePut.ty etcdserverpb.ResponseOp_ResponseTxn.ty; simp
theorem respOpTy_TD : (respOpTyT = respOpTyD) = False := by
  unfold respOpTyD respOpTyT etcdserverpb.ResponseOp_ResponseDeleteRange.ty etcdserverpb.ResponseOp_ResponseTxn.ty; simp

end tys

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The carrier -/

/-- **A frozen leaf's fields (with its sub-messages') and unknown fields** (the carrier's view of a member). -/
def rangeRespFz (p : Loc) (r : RangeRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ rangeRespCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.RangeResponse, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)
def putRespFz (p : Loc) (r : PutRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ putRespCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.PutResponse, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)
def delRangeRespFz (p : Loc) (r : DelRangeRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ delRangeRespCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.DeleteRangeResponse, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)

instance rangeRespFz_persistent (p : Loc) (r : RangeRespC) : Persistent (rangeRespFz (GF := GF) p r) := by
  unfold rangeRespFz; infer_instance
instance putRespFz_persistent (p : Loc) (r : PutRespC) : Persistent (putRespFz (GF := GF) p r) := by
  unfold putRespFz; infer_instance
instance delRangeRespFz_persistent (p : Loc) (r : DelRangeRespC) : Persistent (delRangeRespFz (GF := GF) p r) := by
  unfold delRangeRespFz; infer_instance
instance rangeRespFz_timeless (p : Loc) (r : RangeRespC) : Timeless (rangeRespFz (GF := GF) p r) := by
  unfold rangeRespFz; infer_instance
instance putRespFz_timeless (p : Loc) (r : PutRespC) : Timeless (putRespFz (GF := GF) p r) := by
  unfold putRespFz; infer_instance
instance delRangeRespFz_timeless (p : Loc) (r : DelRangeRespC) : Timeless (delRangeRespFz (GF := GF) p r) := by
  unfold delRangeRespFz; infer_instance

open Iris.ProofMode in
theorem rangeRespFz_agree (p : Loc) (r1 r2 : RangeRespC) :
    rangeRespFz (GF := GF) p r1 ⊢ rangeRespFz p r2 -∗ ⌜rangeRespSize r1 = rangeRespSize r2⌝ := by
  unfold rangeRespFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := rangeRespCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro
  have hr : r1 = r2 := by cases r1; cases r2; simp_all
  rw [hr]

open Iris.ProofMode in
theorem putRespFz_agree (p : Loc) (r1 r2 : PutRespC) :
    putRespFz (GF := GF) p r1 ⊢ putRespFz p r2 -∗ ⌜putRespSize r1 = putRespSize r2⌝ := by
  unfold putRespFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := putRespCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro
  have hr : r1 = r2 := by cases r1; cases r2; simp_all
  rw [hr]

open Iris.ProofMode in
theorem delRangeRespFz_agree (p : Loc) (r1 r2 : DelRangeRespC) :
    delRangeRespFz (GF := GF) p r1 ⊢ delRangeRespFz p r2 -∗ ⌜delRangeRespSize r1 = delRangeRespSize r2⌝ := by
  unfold delRangeRespFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := delRangeRespCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro
  have hr : r1 = r2 := by cases r1; cases r2; simp_all
  rw [hr]

mutual
/-- **A frozen `ResponseOp`'s carrier view**: its `Response` field, its member's, its unknown fields. -/
def respOpFz (p : Loc) : RespOpC → IProp GF
  | ⟨o, uf⟩ => iprop(⌜p ≠ null⌝ ∗ (∃ iv : GoInterface, p.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv ∗
      respOpUFz iv o) ∗
      ∃ us : GoSlice, p.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦□ us ∗ us ↦*□ uf)
/-- **The oneof's member's carrier view**: `nil`, or a non-nil wrapper whose field holds the member. -/
def respOpUFz (iv : GoInterface) : Option RespOpU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦□ q ∗ rangeRespFz q r)
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦□ q ∗ putRespFz q r)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦□ q ∗ delRangeRespFz q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦□ q ∗ txnRespFz q t)
/-- **A frozen `TxnResponse`'s carrier view**: its header's, its flag, its list's slice and elements, its
unknown fields. -/
def txnRespFz (p : Loc) : TxnRespC → IProp GF
  | .mk h s rs uf => iprop(⌜p ≠ null⌝ ∗
      (∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
        p.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph h ∗
        p.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ s ∗
        p.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ respOpsFz ps3 rs) ∗
      ∃ us : GoSlice, p.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦□ us ∗ us ↦*□ uf)
/-- Each element's carrier view. -/
def respOpsFz : List Loc → List RespOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(respOpFz q c ∗ respOpsFz qs cs)
  | _, _ => iprop(False)
end

/-- **A `ResponseOp` level's cells**: its `Response` field frozen, with its member's carrier view. -/
def respOpCells (l : Loc) (c : RespOpC) : IProp GF :=
  iprop(∃ iv : GoInterface, l.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv ∗ respOpUFz iv c.resp)

/-- **A `TxnResponse` level's cells**: its header (with its carrier view), its flag and its list (with its
elements' carrier views) frozen. -/
def txnRespCells (l : Loc) (t : TxnRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
    l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗ optHdrFz ph t.header ∗
    l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ t.succeeded ∗
    l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ respOpsFz ps3 t.responses)

theorem respOpFz_eq (p : Loc) (c : RespOpC) :
    respOpFz (GF := GF) p c = iprop(⌜p ≠ null⌝ ∗ respOpCells p c ∗
      ∃ us : GoSlice, p.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦□ us ∗ us ↦*□ c.uf) := by
  rcases c with ⟨o, uf⟩; rfl

theorem txnRespFz_eq (p : Loc) (t : TxnRespC) :
    txnRespFz (GF := GF) p t = iprop(⌜p ≠ null⌝ ∗ txnRespCells p t ∗
      ∃ us : GoSlice, p.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦□ us ∗ us ↦*□ t.uf) := by
  rcases t with ⟨h, s, rs, uf⟩; rfl

mutual
/-- The carrier views are persistent and timeless (by structural recursion). -/
theorem respOpFz_props (p : Loc) : ∀ c : RespOpC,
    Persistent (respOpFz (GF := GF) p c) ∧ Timeless (respOpFz (GF := GF) p c)
  | ⟨o, uf⟩ => by
    have h1 : ∀ iv, Persistent (respOpUFz (GF := GF) iv o) := fun iv => (respOpUFz_props iv o).1
    have h2 : ∀ iv, Timeless (respOpUFz (GF := GF) iv o) := fun iv => (respOpUFz_props iv o).2
    simp only [respOpFz]; exact ⟨inferInstance, inferInstance⟩
theorem respOpUFz_props (iv : GoInterface) : ∀ o : Option RespOpU,
    Persistent (respOpUFz (GF := GF) iv o) ∧ Timeless (respOpUFz (GF := GF) iv o)
  | none => by simp only [respOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.range r) => by simp only [respOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.put r) => by simp only [respOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.delRange r) => by simp only [respOpUFz]; exact ⟨inferInstance, inferInstance⟩
  | some (.txn t) => by
    have h1 : ∀ q, Persistent (txnRespFz (GF := GF) q t) := fun q => (txnRespFz_props q t).1
    have h2 : ∀ q, Timeless (txnRespFz (GF := GF) q t) := fun q => (txnRespFz_props q t).2
    simp only [respOpUFz]; exact ⟨inferInstance, inferInstance⟩
theorem txnRespFz_props (p : Loc) : ∀ t : TxnRespC,
    Persistent (txnRespFz (GF := GF) p t) ∧ Timeless (txnRespFz (GF := GF) p t)
  | .mk h s rs uf => by
    have h1 : ∀ ps, Persistent (respOpsFz (GF := GF) ps rs) := fun ps => (respOpsFz_props ps rs).1
    have h2 : ∀ ps, Timeless (respOpsFz (GF := GF) ps rs) := fun ps => (respOpsFz_props ps rs).2
    simp only [txnRespFz]; exact ⟨inferInstance, inferInstance⟩
theorem respOpsFz_props : ∀ (ps : List Loc) (cs : List RespOpC),
    Persistent (respOpsFz (GF := GF) ps cs) ∧ Timeless (respOpsFz (GF := GF) ps cs)
  | [], [] => by simp only [respOpsFz]; exact ⟨inferInstance, inferInstance⟩
  | q :: qs, c :: cs => by
    have h1 := (respOpFz_props q c).1
    have h2 := (respOpFz_props q c).2
    have h3 := (respOpsFz_props qs cs).1
    have h4 := (respOpsFz_props qs cs).2
    simp only [respOpsFz]; exact ⟨inferInstance, inferInstance⟩
  | [], _ :: _ => by simp only [respOpsFz]; exact ⟨inferInstance, inferInstance⟩
  | _ :: _, [] => by simp only [respOpsFz]; exact ⟨inferInstance, inferInstance⟩
end

instance respOpFz_persistent (p : Loc) (c : RespOpC) : Persistent (respOpFz (GF := GF) p c) := (respOpFz_props p c).1
instance respOpFz_timeless (p : Loc) (c : RespOpC) : Timeless (respOpFz (GF := GF) p c) := (respOpFz_props p c).2
instance respOpUFz_persistent (iv : GoInterface) (o : Option RespOpU) : Persistent (respOpUFz (GF := GF) iv o) :=
  (respOpUFz_props iv o).1
instance respOpUFz_timeless (iv : GoInterface) (o : Option RespOpU) : Timeless (respOpUFz (GF := GF) iv o) :=
  (respOpUFz_props iv o).2
instance txnRespFz_persistent (p : Loc) (t : TxnRespC) : Persistent (txnRespFz (GF := GF) p t) :=
  (txnRespFz_props p t).1
instance txnRespFz_timeless (p : Loc) (t : TxnRespC) : Timeless (txnRespFz (GF := GF) p t) := (txnRespFz_props p t).2
instance respOpsFz_persistent (ps : List Loc) (cs : List RespOpC) : Persistent (respOpsFz (GF := GF) ps cs) :=
  (respOpsFz_props ps cs).1
instance respOpsFz_timeless (ps : List Loc) (cs : List RespOpC) : Timeless (respOpsFz (GF := GF) ps cs) :=
  (respOpsFz_props ps cs).2

instance respOpCells_persistent (l : Loc) (c : RespOpC) : Persistent (respOpCells (GF := GF) l c) := by
  unfold respOpCells; infer_instance
instance respOpCells_timeless (l : Loc) (c : RespOpC) : Timeless (respOpCells (GF := GF) l c) := by
  unfold respOpCells; infer_instance
instance txnRespCells_persistent (l : Loc) (t : TxnRespC) : Persistent (txnRespCells (GF := GF) l t) := by
  unfold txnRespCells; infer_instance
instance txnRespCells_timeless (l : Loc) (t : TxnRespC) : Timeless (txnRespCells (GF := GF) l t) := by
  unfold txnRespCells; infer_instance

macro "respOp_ty_absurd" h:ident : tactic =>
  `(tactic| (exfalso; simp only [respOpTy_RP, respOpTy_RD, respOpTy_RT, respOpTy_PR, respOpTy_PD, respOpTy_PT,
      respOpTy_DR, respOpTy_DP, respOpTy_DT, respOpTy_TR, respOpTy_TP, respOpTy_TD] at $h:ident))

open Iris.ProofMode

mutual
/-- **Two carrier views of a `ResponseOp` at one location agree on its size** (by structural recursion). -/
theorem respOpFz_agree (p : Loc) : ∀ c1 c2 : RespOpC,
    respOpFz (GF := GF) p c1 ⊢ respOpFz p c2 -∗ ⌜respOpSize c1 = respOpSize c2⌝
  | ⟨o1, u1⟩, ⟨o2, u2⟩ => by
    simp only [respOpFz]
    iintro ⟨-, ⟨%iv1, HR1, HO1⟩, %us1, HU1, HB1⟩ ⟨-, ⟨%iv2, HR2, HO2⟩, %us2, HU2, HB2⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HR1 HR2
    subst e
    ihave %a := respOpUFz_agree iv1 o1 o2 $$ HO1 HO2
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
    subst e
    ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
    ipureintro
    rw [respOpSize_eq, respOpSize_eq]
    simp only at a e2 ⊢
    rw [a, e2]
/-- Two carrier views of the oneof agree on the member's size. -/
theorem respOpUFz_agree (iv : GoInterface) : ∀ o1 o2 : Option RespOpU,
    respOpUFz (GF := GF) iv o1 ⊢ respOpUFz iv o2 -∗ ⌜respOpUSize o1 = respOpUSize o2⌝
  | none, none => by simp only [respOpUFz]; iintro _ _; ipureintro; simp
  | none, some (.range _) => by
    simp only [respOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | none, some (.put _) => by
    simp only [respOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | none, some (.delRange _) => by
    simp only [respOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | none, some (.txn _) => by
    simp only [respOpUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2
  | some (.range _), none => by
    simp only [respOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.put _), none => by
    simp only [respOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.delRange _), none => by
    simp only [respOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.txn _), none => by
    simp only [respOpUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2
  | some (.range r1), some (.range r2) => by
    simp only [respOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := rangeRespFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [respOpUSize, a]
  | some (.put r1), some (.put r2) => by
    simp only [respOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := putRespFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [respOpUSize, a]
  | some (.delRange r1), some (.delRange r2) => by
    simp only [respOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := delRangeRespFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [respOpUSize, a]
  | some (.txn t1), some (.txn t2) => by
    simp only [respOpUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := txnRespFz_agree q1 t1 t2 $$ HQ1 HQ2
    ipureintro; simp [respOpUSize, a]
  | some (.range _), some (.put _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.range _), some (.delRange _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.range _), some (.txn _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.put _), some (.range _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.put _), some (.delRange _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.put _), some (.txn _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.delRange _), some (.range _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.delRange _), some (.put _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.delRange _), some (.txn _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.txn _), some (.range _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.txn _), some (.put _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
  | some (.txn _), some (.delRange _) => by
    simp only [respOpUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); respOp_ty_absurd hT
/-- Two carrier views of a `TxnResponse` at one location agree on its size. -/
theorem txnRespFz_agree (p : Loc) : ∀ t1 t2 : TxnRespC,
    txnRespFz (GF := GF) p t1 ⊢ txnRespFz p t2 -∗ ⌜txnRespSize t1 = txnRespSize t2⌝
  | .mk h1 s1 rs1 u1, .mk h2 s2 rs2 u2 => by
    simp only [txnRespFz]
    iintro ⟨-, ⟨%ph, %sl, %ps, A1, A2, A3, A4, A5, A6⟩, %us1, HU1, HB1⟩
      ⟨-, ⟨%ph', %sl', %ps', A1', A2', A3', A4', A5', A6'⟩, %us2, HU2, HB2⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
    ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ A4 A4'
    subst e1 e4
    ihave %a0 := optHdrFz_agree ph h1 h2 $$ A2 A2'
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ A3 A3'
    ihave %f := ownSlice_agree _ _ _ _ _ $$ A5 A5'
    subst f
    ihave %a3 := respOpsFz_agree ps rs1 rs2 $$ A6 A6'
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
    subst e
    ihave %e5 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
    ipureintro
    simp only [txnRespSize]
    rw [a0, e3, a3, e5]
/-- Two carrier views of a list of `ResponseOp`s at the same locations agree on the list's size. -/
theorem respOpsFz_agree : ∀ (ps : List Loc) (cs1 cs2 : List RespOpC),
    respOpsFz (GF := GF) ps cs1 ⊢ respOpsFz ps cs2 -∗ ⌜respOpsSize cs1 = respOpsSize cs2⌝
  | [], [], [] => by iintro _ _; ipureintro; rfl
  | [], [], _ :: _ => by simp only [respOpsFz]; iintro _ H; iexfalso; iexact H
  | [], _ :: _, _ => by simp only [respOpsFz]; iintro H; iexfalso; iexact H
  | _ :: _, [], _ => by simp only [respOpsFz]; iintro H; iexfalso; iexact H
  | _ :: _, _ :: _, [] => by simp only [respOpsFz]; iintro _ H; iexfalso; iexact H
  | q :: qs, c1 :: cs1, c2 :: cs2 => by
    simp only [respOpsFz]
    iintro ⟨A1, B1⟩ ⟨A2, B2⟩
    ihave %a := respOpFz_agree q c1 c2 $$ A1 A2
    ihave %b := respOpsFz_agree qs cs1 cs2 $$ B1 B2
    ipureintro; simp [respOpsSize, a, b]
end

end defs

open Iris.ProofMode in
/-- **`ResponseOp`'s carrier**: its `Response` field frozen with its member's carrier view, at a content of
size `n` with unknown fields `uf`. -/
instance pbLevelCells_respOp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.ResponseOp where
  cells l uf n := iprop(∃ c : RespOpC, respOpCells l c ∗ ⌜c.uf = uf ∧ respOpSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    unfold respOpCells
    iintro ⟨%c1, ⟨%iv1, H1, U1⟩, %h1⟩ ⟨%c2, ⟨%iv2, H2, U2⟩, %h2⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    subst e
    ihave %a := respOpUFz_agree iv1 c1.resp c2.resp $$ U1 U2
    ipureintro
    rw [← h1.2, ← h2.2, respOpSize_eq, respOpSize_eq, a, h1.1, h2.1]

open Iris.ProofMode in
/-- **`TxnResponse`'s carrier**: its header, flag and list frozen, with their carrier views. -/
instance pbLevelCells_txnResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.TxnResponse where
  cells l uf n := iprop(∃ t : TxnRespC, txnRespCells l t ∗ ⌜t.uf = uf ∧ txnRespSize t = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    unfold txnRespCells
    iintro ⟨%t1, ⟨%ph, %sl, %ps, A1, A2, A3, A4, A5, A6⟩, %h1⟩
      ⟨%t2, ⟨%ph', %sl', %ps', A1', A2', A3', A4', A5', A6'⟩, %h2⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
    ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ A4 A4'
    subst e1 e4
    ihave %a0 := optHdrFz_agree ph _ _ $$ A2 A2'
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ A3 A3'
    ihave %f := ownSlice_agree _ _ _ _ _ $$ A5 A5'
    subst f
    ihave %a3 := respOpsFz_agree ps _ _ $$ A6 A6'
    ipureintro
    rw [← h1.2, ← h2.2, txnRespSize_eq, txnRespSize_eq, a0, e3, a3, h1.1, h2.1]

theorem pbCells_respOp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.ResponseOp l uf n =
      iprop(∃ c : RespOpC, respOpCells l c ∗ ⌜c.uf = uf ∧ respOpSize c = n⌝) := rfl

theorem pbCells_txnResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.TxnResponse l uf n =
      iprop(∃ t : TxnRespC, txnRespCells l t ∗ ⌜t.uf = uf ∧ txnRespSize t = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The frozen objects -/

mutual
/-- **A frozen `*ResponseOp` holding exactly `c`**: its `Response` field frozen at its member (frozen), its
hidden fields in `pbMsg`. -/
def respOpRoC (l : Loc) : RespOpC → IProp GF
  | ⟨o, uf⟩ => iprop(⌜l ≠ null⌝ ∗ (∃ iv : GoInterface, l.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv ∗
      respOpURo iv o) ∗ pbMsg etcdserverpb.ResponseOp l uf ∗ ⌜ufWire respOpSchema uf⌝)
/-- **The oneof frozen at its member**: `nil`, or a non-nil wrapper whose field `↦□` a frozen member. -/
def respOpURo (iv : GoInterface) : Option RespOpU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦□ q ∗ rangeRespRoC q r)
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦□ q ∗ putRespRoC q r)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦□ q ∗ delRangeRespRoC q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦□ q ∗ txnRespRoC q t)
/-- **A frozen `*TxnResponse` holding exactly `t`**: its header frozen (or nil), its flag, its list frozen at
its (frozen) elements, its hidden fields in `pbMsg`. -/
def txnRespRoC (l : Loc) : TxnRespC → IProp GF
  | .mk h s rs uf => iprop(⌜l ≠ null⌝ ∗
      (∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗ optHdr ph h ∗
        l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ s ∗
        l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ respOpsRoC ps3 rs) ∗
      pbMsg etcdserverpb.TxnResponse l uf ∗ ⌜ufWire txnRespSchema uf⌝)
/-- Each element frozen. -/
def respOpsRoC : List Loc → List RespOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(respOpRoC q c ∗ respOpsRoC qs cs)
  | _, _ => iprop(False)
end

/-- A frozen `ResponseOp`'s `Response` field at its frozen member. -/
def respOpSubs (l : Loc) (c : RespOpC) : IProp GF :=
  iprop(∃ iv : GoInterface, l.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv ∗ respOpURo iv c.resp)

/-- A frozen `TxnResponse`'s header, flag and list at its frozen elements. -/
def txnRespSubs (l : Loc) (t : TxnRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
    l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗ optHdr ph t.header ∗
    l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ t.succeeded ∗
    l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ respOpsRoC ps3 t.responses)

theorem respOpRoC_eq (l : Loc) (c : RespOpC) :
    respOpRoC (GF := GF) l c = iprop(⌜l ≠ null⌝ ∗ respOpSubs l c ∗ pbMsg etcdserverpb.ResponseOp l c.uf ∗
      ⌜ufWire respOpSchema c.uf⌝) := by
  rcases c with ⟨o, uf⟩; rfl

theorem txnRespRoC_eq (l : Loc) (t : TxnRespC) :
    txnRespRoC (GF := GF) l t = iprop(⌜l ≠ null⌝ ∗ txnRespSubs l t ∗ pbMsg etcdserverpb.TxnResponse l t.uf ∗
      ⌜ufWire txnRespSchema t.uf⌝) := by
  rcases t with ⟨h, s, rs, uf⟩; rfl

mutual
theorem respOpRoC_pers (l : Loc) : ∀ c : RespOpC, Persistent (respOpRoC (GF := GF) l c)
  | ⟨o, uf⟩ => by
    have h1 : ∀ iv, Persistent (respOpURo (GF := GF) iv o) := fun iv => respOpURo_pers iv o
    simp only [respOpRoC]; infer_instance
theorem respOpURo_pers (iv : GoInterface) : ∀ o : Option RespOpU, Persistent (respOpURo (GF := GF) iv o)
  | none => by simp only [respOpURo]; infer_instance
  | some (.range r) => by simp only [respOpURo]; infer_instance
  | some (.put r) => by simp only [respOpURo]; infer_instance
  | some (.delRange r) => by simp only [respOpURo]; infer_instance
  | some (.txn t) => by
    have h1 : ∀ q, Persistent (txnRespRoC (GF := GF) q t) := fun q => txnRespRoC_pers q t
    simp only [respOpURo]; infer_instance
theorem txnRespRoC_pers (l : Loc) : ∀ t : TxnRespC, Persistent (txnRespRoC (GF := GF) l t)
  | .mk h s rs uf => by
    have h1 : ∀ ps, Persistent (respOpsRoC (GF := GF) ps rs) := fun ps => respOpsRoC_pers ps rs
    simp only [txnRespRoC]; infer_instance
theorem respOpsRoC_pers : ∀ (ps : List Loc) (cs : List RespOpC), Persistent (respOpsRoC (GF := GF) ps cs)
  | [], [] => by simp only [respOpsRoC]; infer_instance
  | q :: qs, c :: cs => by
    have h1 := respOpRoC_pers q c
    have h2 := respOpsRoC_pers qs cs
    simp only [respOpsRoC]; infer_instance
  | [], _ :: _ => by simp only [respOpsRoC]; infer_instance
  | _ :: _, [] => by simp only [respOpsRoC]; infer_instance
end

instance respOpRoC_persistent (l : Loc) (c : RespOpC) : Persistent (respOpRoC (GF := GF) l c) := respOpRoC_pers l c
instance respOpURo_persistent (iv : GoInterface) (o : Option RespOpU) : Persistent (respOpURo (GF := GF) iv o) :=
  respOpURo_pers iv o
instance txnRespRoC_persistent (l : Loc) (t : TxnRespC) : Persistent (txnRespRoC (GF := GF) l t) :=
  txnRespRoC_pers l t
instance respOpsRoC_persistent (ps : List Loc) (cs : List RespOpC) : Persistent (respOpsRoC (GF := GF) ps cs) :=
  respOpsRoC_pers ps cs
instance respOpSubs_persistent (l : Loc) (c : RespOpC) : Persistent (respOpSubs (GF := GF) l c) := by
  unfold respOpSubs; infer_instance
instance txnRespSubs_persistent (l : Loc) (t : TxnRespC) : Persistent (txnRespSubs (GF := GF) l t) := by
  unfold txnRespSubs; infer_instance

/-! ### A frozen object's carrier view and validity -/

theorem rangeRespRoC_fz (q : Loc) (r : RangeRespC) : rangeRespRoC (GF := GF) q r ⊢ rangeRespFz q r := by
  unfold rangeRespRoC rangeRespFz rangeRespSubs rangeRespCells pbMsg
  iintro ⟨%h, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #H5, #Hh, #Hk⟩, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  isplitr
  · iexists ph, ss, ps
    iframe H1 H2 H3 H4 H5
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply kvsRoC_fz; iexact Hk
  iexists us; iframe HU HB
theorem putRespRoC_fz (q : Loc) (r : PutRespC) : putRespRoC (GF := GF) q r ⊢ putRespFz q r := by
  unfold putRespRoC putRespFz putRespSubs putRespCells pbMsg
  iintro ⟨%h, ⟨%ph, %pk, #H1, #H2, #Hh, #Hk⟩, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  isplitr
  · iexists ph, pk
    iframe H1 H2
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply optKv_fz; iexact Hk
  iexists us; iframe HU HB
theorem delRangeRespRoC_fz (q : Loc) (r : DelRangeRespC) : delRangeRespRoC (GF := GF) q r ⊢ delRangeRespFz q r := by
  unfold delRangeRespRoC delRangeRespFz delRangeRespSubs delRangeRespCells pbMsg
  iintro ⟨%h, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #Hh, #Hk⟩, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  isplitr
  · iexists ph, ss, ps
    iframe H1 H2 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply kvsRoC_fz; iexact Hk
  iexists us; iframe HU HB

mutual
/-- **A frozen object's carrier view** (by structural recursion). -/
theorem respOpRoC_fz (l : Loc) : ∀ c : RespOpC, respOpRoC (GF := GF) l c ⊢ respOpFz l c
  | ⟨o, uf⟩ => by
    simp only [respOpRoC, respOpFz]
    iintro ⟨%h, ⟨%iv, #HR, #HO⟩, #Hpb, -⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HB⟩, -⟩
    isplitr; · ipureintro; exact h
    isplitl
    · iexists iv; iframe HR; iapply respOpURo_fz iv o; iexact HO
    iexists us; iframe HU HB
theorem respOpURo_fz (iv : GoInterface) : ∀ o : Option RespOpU, respOpURo (GF := GF) iv o ⊢ respOpUFz iv o
  | none => by simp only [respOpURo, respOpUFz]; exact .rfl
  | some (.range r) => by
    simp only [respOpURo, respOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply rangeRespRoC_fz; iexact HQ
  | some (.put r) => by
    simp only [respOpURo, respOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply putRespRoC_fz; iexact HQ
  | some (.delRange r) => by
    simp only [respOpURo, respOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply delRangeRespRoC_fz; iexact HQ
  | some (.txn t) => by
    simp only [respOpURo, respOpUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply txnRespRoC_fz q t; iexact HQ
theorem txnRespRoC_fz (l : Loc) : ∀ t : TxnRespC, txnRespRoC (GF := GF) l t ⊢ txnRespFz l t
  | .mk h s rs uf => by
    simp only [txnRespRoC, txnRespFz]
    iintro ⟨%hl, ⟨%ph, %s3, %ps3, #A1, #A2, #A3, #A4, #A5, #A6⟩, #Hpb, -⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HB⟩, -⟩
    isplitr; · ipureintro; exact hl
    isplitl
    · iexists ph, s3, ps3
      iframe A1 A3 A4 A5
      isplitl
      · iapply optHdr_fz; iexact A2
      · iapply respOpsRoC_fz ps3 rs; iexact A6
    iexists us; iframe HU HB
theorem respOpsRoC_fz : ∀ (ps : List Loc) (cs : List RespOpC), respOpsRoC (GF := GF) ps cs ⊢ respOpsFz ps cs
  | [], [] => by simp only [respOpsRoC, respOpsFz]; exact .rfl
  | q :: qs, c :: cs => by
    simp only [respOpsRoC, respOpsFz]
    iintro ⟨#A, #B⟩
    isplitl
    · iapply respOpRoC_fz q c; iexact A
    · iapply respOpsRoC_fz qs cs; iexact B
  | [], _ :: _ => by simp only [respOpsRoC, respOpsFz]; exact .rfl
  | _ :: _, [] => by simp only [respOpsRoC, respOpsFz]; exact .rfl
end

/-- A frozen `ResponseOp`'s visible fields are its carrier at its size. -/
theorem respOpRoC_cells (l : Loc) (c : RespOpC) :
    respOpRoC (GF := GF) l c ⊢ pbCells etcdserverpb.ResponseOp l c.uf (respOpSize c) := by
  rw [pbCells_respOp]
  iintro #H
  ihave #Hf := respOpRoC_fz l c $$ H
  rw [respOpFz_eq]
  icases Hf with ⟨-, #Hc, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- A frozen `TxnResponse`'s visible fields are its carrier at its size. -/
theorem txnRespRoC_cells (l : Loc) (t : TxnRespC) :
    txnRespRoC (GF := GF) l t ⊢ pbCells etcdserverpb.TxnResponse l t.uf (txnRespSize t) := by
  rw [pbCells_txnResp]
  iintro #H
  ihave #Hf := txnRespRoC_fz l t $$ H
  rw [txnRespFz_eq]
  icases Hf with ⟨-, #Hc, -⟩
  iexists t
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-! ## A decoded leaf, frozen -/

/-- A decoded header (or nil), frozen. -/
theorem optHdrDec_freeze (p : Loc) (o : Option HdrC) (hu : ∀ h, o = some h → ufWire respHeaderSchema h.uf)
    (E : CoPset) : optHdrDec (GF := GF) p o ⊢ |={E}=> optHdr p o := by
  cases hh : o with
  | none => simp only [optHdrDec, optHdr]; iintro H; imodintro; iexact H
  | some h =>
    simp only [optHdrDec, optHdr]
    iapply (hdrDecSt_freeze _ h (hu h hh) E)

/-- A decoded `KeyValue` (or nil), frozen. -/
theorem optKvDec_freeze (p : Loc) (o : Option KvC) (hu : ∀ k, o = some k → ufWire kvSchema k.uf)
    (E : CoPset) : optKvDec (GF := GF) p o ⊢ |={E}=> optKv p o := by
  cases hk : o with
  | none => simp only [optKvDec, optKv]; iintro H; imodintro; iexact H
  | some k =>
    simp only [optKvDec, optKv]
    iapply (kvDecSt_freeze _ k (hu k hk) E)

theorem rangeRespDecSt_freezeRo (l : Loc) (c : RangeRespC) (hu : rangeRespUfValid c) (E : CoPset) :
    rangeRespDecSt (GF := GF) l c ⊢ |={E}=> rangeRespRoC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold rangeRespDecSt rangeRespRoC rangeRespSubs
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (optHdrDec_freeze v.Header' c.header hu1 E) $$ Hh with #Hh
  imod (kvsDec_freeze ps E c.kvs hu2) $$ Hks with #Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, ss, mo, co, us, sc⟩
  obtain ⟨h1, h2⟩ := Hd
  simp only at h1 h2 ⊢
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Kvs with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ More with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Count with #F4
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc etcdserverpb.RangeResponse l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.RangeResponse.ty) c.uf
        rw [pbSchemaOf_rangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ph, ss, ps
    iframe F1 F2 F3 F4 Hps Hh Hks
  iframe Hpb
  ipureintro; exact hu0

theorem putRespDecSt_freezeRo (l : Loc) (c : PutRespC) (hu : putRespUfValid c) (E : CoPset) :
    putRespDecSt (GF := GF) l c ⊢ |={E}=> putRespRoC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold putRespDecSt putRespRoC putRespSubs
  iintro ⟨%v, Hl, Hh, Hk, HUs, -⟩
  imod (optHdrDec_freeze v.Header' c.header hu1 E) $$ Hh with #Hh
  imod (optKvDec_freeze v.PrevKv' c.prevKv hu2 E) $$ Hk with #Hk
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, pk, us, sc⟩
  simp only
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F2
  imod pbMsg_alloc etcdserverpb.PutResponse l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.PutResponse.ty) c.uf
        rw [pbSchemaOf_putResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ph, pk
    iframe F1 F2 Hh Hk
  iframe Hpb
  ipureintro; exact hu0

theorem delRangeRespDecSt_freezeRo (l : Loc) (c : DelRangeRespC) (hu : delRangeRespUfValid c) (E : CoPset) :
    delRangeRespDecSt (GF := GF) l c ⊢ |={E}=> delRangeRespRoC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold delRangeRespDecSt delRangeRespRoC delRangeRespSubs
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (optHdrDec_freeze v.Header' c.header hu1 E) $$ Hh with #Hh
  imod (kvsDec_freeze ps E c.prevKvs hu2) $$ Hks with #Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, dl, ss, us, sc⟩
  simp only at Hd ⊢
  subst Hd
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Deleted with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKvs with #F3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc etcdserverpb.DeleteRangeResponse l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.DeleteRangeResponse.ty) c.uf
        rw [pbSchemaOf_delRangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ph, ss, ps
    iframe F1 F2 F3 Hps Hh Hks
  iframe Hpb
  ipureintro; exact hu0

end defs2

end EtcdPb
end EtcdGrove
end Perennial

/-
**An owned request freezes** (`PbOwned`'s `ownC`, which is also the decoded object, to `PbModelC`'s `roC`), for the
requests of `ReqEncM.lean` whose receiver reads a frozen message: `PbOwnFreezeReq.lean`'s proofs.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqEncM
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **An owned `DefragmentRequest` freezes.** -/
theorem defragReqOwnC_freeze (l : Loc) (c : DefragReqC) (E : CoPset) :
    defragReqOwnC (GF := GF) l c ⊢ |={E}=> defragReqRoC l c := by
  unfold defragReqOwnC defragReqOwnAt defragReqOwnV defragReqRoC defragReqCells defragReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.DefragmentRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.DefragmentRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.DefragmentRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.DefragmentRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `HashKVRequest` freezes.** -/
theorem hashKVReqOwnC_freeze (l : Loc) (c : HashKVReqC) (E : CoPset) :
    hashKVReqOwnC (GF := GF) l c ⊢ |={E}=> hashKVReqRoC l c := by
  unfold hashKVReqOwnC hashKVReqOwnAt hashKVReqOwnV hashKVReqRoC hashKVReqCells hashKVReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, hu0⟩ := Hv
  subst h0
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Revision with #F0
  imod pbMsg_alloc_frac etcdserverpb.HashKVRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.HashKVRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.HashKVRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.HashKVRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F0
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AlarmRequest` freezes.** -/
theorem alarmReqOwnC_freeze (l : Loc) (c : AlarmReqC) (E : CoPset) :
    alarmReqOwnC (GF := GF) l c ⊢ |={E}=> alarmReqRoC l c := by
  unfold alarmReqOwnC alarmReqOwnAt alarmReqOwnV alarmReqRoC alarmReqCells alarmReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, x1, x2, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, h1, h2, hu0⟩ := Hv
  subst h0 h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Action with #F0
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MemberID with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Alarm with #F2
  imod pbMsg_alloc_frac etcdserverpb.AlarmRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AlarmRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AlarmRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AlarmRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F0 F1 F2
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `MoveLeaderRequest` freezes.** -/
theorem moveLeaderReqOwnC_freeze (l : Loc) (c : MoveLeaderReqC) (E : CoPset) :
    moveLeaderReqOwnC (GF := GF) l c ⊢ |={E}=> moveLeaderReqRoC l c := by
  unfold moveLeaderReqOwnC moveLeaderReqOwnAt moveLeaderReqOwnV moveLeaderReqRoC moveLeaderReqCells moveLeaderReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, hu0⟩ := Hv
  subst h0
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TargetID with #F0
  imod pbMsg_alloc_frac etcdserverpb.MoveLeaderRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.MoveLeaderRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.MoveLeaderRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.MoveLeaderRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F0
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `StatusRequest` freezes.** -/
theorem statusReqOwnC_freeze (l : Loc) (c : StatusReqC) (E : CoPset) :
    statusReqOwnC (GF := GF) l c ⊢ |={E}=> statusReqRoC l c := by
  unfold statusReqOwnC statusReqOwnAt statusReqOwnV statusReqRoC statusReqCells statusReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.StatusRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.StatusRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.StatusRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.StatusRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthDisableRequest` freezes.** -/
theorem authDisableReqOwnC_freeze (l : Loc) (c : AuthDisableReqC) (E : CoPset) :
    authDisableReqOwnC (GF := GF) l c ⊢ |={E}=> authDisableReqRoC l c := by
  unfold authDisableReqOwnC authDisableReqOwnAt authDisableReqOwnV authDisableReqRoC authDisableReqCells authDisableReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.AuthDisableRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthDisableRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthDisableRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthDisableRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `DowngradeRequest` freezes.** -/
theorem downgradeReqOwnC_freeze (l : Loc) (c : DowngradeReqC) (E : CoPset) :
    downgradeReqOwnC (GF := GF) l c ⊢ |={E}=> downgradeReqRoC l c := by
  unfold downgradeReqOwnC downgradeReqOwnAt downgradeReqOwnV downgradeReqRoC downgradeReqCells downgradeReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, x1, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, h1, hu0⟩ := Hv
  subst h0 h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Action with #F0
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Version with #F1
  imod pbMsg_alloc_frac etcdserverpb.DowngradeRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.DowngradeRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.DowngradeRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.DowngradeRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F0 F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthUserDeleteRequest` freezes.** -/
theorem authUserDeleteReqOwnC_freeze (l : Loc) (c : AuthUserDeleteReqC) (E : CoPset) :
    authUserDeleteReqOwnC (GF := GF) l c ⊢ |={E}=> authUserDeleteReqRoC l c := by
  unfold authUserDeleteReqOwnC authUserDeleteReqOwnAt authUserDeleteReqOwnV authUserDeleteReqRoC authUserDeleteReqCells authUserDeleteReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, hu0⟩ := Hv
  subst h0
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #F0
  imod pbMsg_alloc_frac etcdserverpb.AuthUserDeleteRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthUserDeleteRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthUserDeleteRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthUserDeleteRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F0
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthUserRevokeRoleRequest` freezes.** -/
theorem authUserRevokeRoleReqOwnC_freeze (l : Loc) (c : AuthUserRevokeRoleReqC) (E : CoPset) :
    authUserRevokeRoleReqOwnC (GF := GF) l c ⊢ |={E}=> authUserRevokeRoleReqRoC l c := by
  unfold authUserRevokeRoleReqOwnC authUserRevokeRoleReqOwnAt authUserRevokeRoleReqOwnV authUserRevokeRoleReqRoC authUserRevokeRoleReqCells authUserRevokeRoleReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, x1, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, h1, hu0⟩ := Hv
  subst h0 h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #F0
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Role with #F1
  imod pbMsg_alloc_frac etcdserverpb.AuthUserRevokeRoleRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthUserRevokeRoleRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthUserRevokeRoleRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthUserRevokeRoleRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F0 F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleRevokePermissionRequest` freezes.** -/
theorem authRoleRevokePermissionReqOwnC_freeze (l : Loc) (c : AuthRoleRevokePermissionReqC) (E : CoPset) :
    authRoleRevokePermissionReqOwnC (GF := GF) l c ⊢ |={E}=> authRoleRevokePermissionReqRoC l c := by
  unfold authRoleRevokePermissionReqOwnC authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqOwnV authRoleRevokePermissionReqRoC authRoleRevokePermissionReqCells authRoleRevokePermissionReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%d0, HS0⟩, ⟨%d1, HS1⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, x1, x2, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, hu0⟩ := Hv
  subst h0
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Role with #F0
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F2
  imod ownSlice_persist _ _ _ $$ HS0 with #HS0
  imod ownSlice_persist _ _ _ $$ HS1 with #HS1
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleRevokePermissionRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthRoleRevokePermissionRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthRoleRevokePermissionRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthRoleRevokePermissionRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists x1, x2
    iframe F0 F1 F2 HS0 HS1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleDeleteRequest` freezes.** -/
theorem authRoleDeleteReqOwnC_freeze (l : Loc) (c : AuthRoleDeleteReqC) (E : CoPset) :
    authRoleDeleteReqOwnC (GF := GF) l c ⊢ |={E}=> authRoleDeleteReqRoC l c := by
  unfold authRoleDeleteReqOwnC authRoleDeleteReqOwnAt authRoleDeleteReqOwnV authRoleDeleteReqRoC authRoleDeleteReqCells authRoleDeleteReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, hu0⟩ := Hv
  subst h0
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Role with #F0
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleDeleteRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthRoleDeleteRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthRoleDeleteRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthRoleDeleteRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F0
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthUserGetRequest` freezes.** -/
theorem authUserGetReqOwnC_freeze (l : Loc) (c : AuthUserGetReqC) (E : CoPset) :
    authUserGetReqOwnC (GF := GF) l c ⊢ |={E}=> authUserGetReqRoC l c := by
  unfold authUserGetReqOwnC authUserGetReqOwnAt authUserGetReqOwnV authUserGetReqRoC authUserGetReqCells authUserGetReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, hu0⟩ := Hv
  subst h0
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #F0
  imod pbMsg_alloc_frac etcdserverpb.AuthUserGetRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthUserGetRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthUserGetRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthUserGetRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F0
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthUserListRequest` freezes.** -/
theorem authUserListReqOwnC_freeze (l : Loc) (c : AuthUserListReqC) (E : CoPset) :
    authUserListReqOwnC (GF := GF) l c ⊢ |={E}=> authUserListReqRoC l c := by
  unfold authUserListReqOwnC authUserListReqOwnAt authUserListReqOwnV authUserListReqRoC authUserListReqCells authUserListReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.AuthUserListRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthUserListRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthUserListRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthUserListRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleGetRequest` freezes.** -/
theorem authRoleGetReqOwnC_freeze (l : Loc) (c : AuthRoleGetReqC) (E : CoPset) :
    authRoleGetReqOwnC (GF := GF) l c ⊢ |={E}=> authRoleGetReqRoC l c := by
  unfold authRoleGetReqOwnC authRoleGetReqOwnAt authRoleGetReqOwnV authRoleGetReqRoC authRoleGetReqCells authRoleGetReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, x0, us, sc'⟩
  simp only at Hv
  obtain ⟨h0, hu0⟩ := Hv
  subst h0
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Role with #F0
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleGetRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthRoleGetRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthRoleGetRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthRoleGetRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F0
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleListRequest` freezes.** -/
theorem authRoleListReqOwnC_freeze (l : Loc) (c : AuthRoleListReqC) (E : CoPset) :
    authRoleListReqOwnC (GF := GF) l c ⊢ |={E}=> authRoleListReqRoC l c := by
  unfold authRoleListReqOwnC authRoleListReqOwnAt authRoleListReqOwnV authRoleListReqRoC authRoleListReqCells authRoleListReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleListRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthRoleListRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthRoleListRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthRoleListRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthStatusRequest` freezes.** -/
theorem authStatusReqOwnC_freeze (l : Loc) (c : AuthStatusReqC) (E : CoPset) :
    authStatusReqOwnC (GF := GF) l c ⊢ |={E}=> authStatusReqRoC l c := by
  unfold authStatusReqOwnC authStatusReqOwnAt authStatusReqOwnV authStatusReqRoC authStatusReqCells authStatusReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.AuthStatusRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthStatusRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthStatusRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthStatusRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

end freeze

end EtcdPb
end EtcdGrove
end Perennial

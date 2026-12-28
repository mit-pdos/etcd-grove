/-
**The main tree's interpretation of grpc's message registries** (etcd-grove#94 batch A, convention G-6:
`notes/axiom-review/pinA-reg.md`): `grpcReqModelOf.interp`, `grpcRepModelOf.interp`, `streamReqModelOf.interp`
and `streamRepModelOf.interp`, each the closed table of the registrations the main tree makes in that registry
(every registration axiom `pb*T_reg`/`pb*_reqReg`/`pb*_repReg` naming it), and the witness `<axiom>_witness` of
each of those axioms: the axiom with the registry read as its `interp`.

A registry (`InvGrpcBase.lean`, `InvGrpcStream.lean`) is one model per Go type and role: the record a server
and its clients agree on for the type's messages (`GrpcMethod.reqReg`/`repReg`). `etc/ModelParamCheck.lean`'s
rule 3 enforces that each Go type is registered at most once per registry, so the registrations of one
registry are the graph of a partial function from Go types to records, and the table below is that function:
every registered type to its record, every other type to `none`. No Go type is registered twice in one
registry here (checked when this table was written, 2026-12-16; a second registration would be a second
equation for the same type, and this module would not prove both).

The records exist at `HasLC.hasLC` (the instance every registration is stated at); at any other `hlc` the
table is empty. Each table has exactly the binders of its opaque, so the pin gate reads the constant itself off
each witness.

QuePaxa's registrations (`QuePaxa/Proof/raxos/replica/src/PerTypeConsensus.lean`) have their own table of the
same names in that tree, which never imports this module (one environment loads one or the other).

The Go message types (etcd: the fork's `api/etcdserverpb/rpc.pb.go` at the pin of `etc/goose.py`'s project
`etcd`; protobuf: `google.golang.org/protobuf` v1.36.12, `types/known/wrapperspb/wrappers.pb.go`):
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthAdmin
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthQuery
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDowngradeMsg
public import Proof.go_etcd_io.etcd.client.v3.PerTypeTxn
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PerTypeStringValue
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeWatch
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PerTypeLeaseKeepAlive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeRangeStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotModels
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section interp


/-- **The main tree's `grpcReqModelOf`**: the one model of each Go type registered as
a unary method's request (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueT` (`PerTypeStringValue.lean`, `pbStringValueT_reqReg`).
- Maintenance's Downgrade request uses `etcd_dist.pbDowngradeRequestT`.
- `etcdserverpb.TxnRequest` (`api/etcdserverpb/rpc.pb.go:1462`)
  to `pbTxnRequestT` (`PerTypeTxn.lean`, `pbTxnRequestT_reg`).
Each record's `ReqSat` is proved beside its registration (Maintenance uses `MaintMsgSat.lean`). -/
def grpcReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty then
      some (etcd_dist.pbDowngradeRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty then
      some (pbTxnRequestT (GF := GF) (hG := h) (sem := s))
    else none
  | _, _, _ => fun _ => none

open Classical in
/-- **The main tree's `grpcRepModelOf`**: the one model of each Go type registered as
a unary method's reply (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `etcdserverpb.AuthUserAddResponse` (`api/etcdserverpb/rpc.pb.go:5504`)
  to `pbAuthUserAddResponseT` (`PerTypeAuth.lean`, `pbAuthUserAddResponseT_reg`);
- `etcdserverpb.AuthUserGrantRoleResponse` (`api/etcdserverpb/rpc.pb.go:5688`)
  to `pbAuthUserGrantRoleResponseT` (`PerTypeAuth.lean`, `pbAuthUserGrantRoleResponseT_reg`);
- `etcdserverpb.AuthRoleAddResponse` (`api/etcdserverpb/rpc.pb.go:5776`)
  to `pbAuthRoleAddResponseT` (`PerTypeAuth.lean`, `pbAuthRoleAddResponseT_reg`);
- `etcdserverpb.AuthRoleGrantPermissionResponse` (`api/etcdserverpb/rpc.pb.go:6020`)
  to `pbAuthRoleGrantPermissionResponseT` (`PerTypeAuth.lean`, `pbAuthRoleGrantPermissionResponseT_reg`);
- `etcdserverpb.AuthEnableResponse` (`api/etcdserverpb/rpc.pb.go:5302`)
  to `pbAuthEnableResponseT` (`PerTypeAuth.lean`, `pbAuthEnableResponseT_reg`);
- `etcdserverpb.AuthenticateResponse` (`api/etcdserverpb/rpc.pb.go:5451`)
  to `pbAuthenticateResponseT` (`PerTypeAuth.lean`, `pbAuthenticateResponseT_reg`);
- `etcdserverpb.RangeResponse` (`api/etcdserverpb/rpc.pb.go:692`)
  to `pbRangeResponseT` (`PerTypeKV.lean`, `pbRangeResponseT_reg`);
- `etcdserverpb.DeleteRangeResponse` (`api/etcdserverpb/rpc.pb.go:981`)
  to `pbDeleteRangeResponseT` (`PerTypeKVRest.lean`, `pbDeleteRangeResponseT_reg`);
- `etcdserverpb.TxnResponse` (`api/etcdserverpb/rpc.pb.go:1529`)
  to `pbTxnResponseT` (`PerTypeKVRest.lean`, `pbTxnResponseT_reg`; until #100's owned reply key-values its record
  was stated under `go_etcd_io.etcd.client.v3.Assumptions`, through `txnRespMsg`);
- `etcdserverpb.CompactionResponse` (`api/etcdserverpb/rpc.pb.go:1650`)
  to `pbCompactionResponseT` (`PerTypeKVRest.lean`, `pbCompactionResponseT_reg`);
- `etcdserverpb.LeaseGrantResponse` (`api/etcdserverpb/rpc.pb.go:2485`)
  to `pbLeaseGrantResponseT` (`PerTypeLease.lean`, `pbLeaseGrantResponseT_reg`);
- `etcdserverpb.LeaseRevokeResponse` (`api/etcdserverpb/rpc.pb.go:2600`)
  to `pbLeaseRevokeResponseT` (`PerTypeLease.lean`, `pbLeaseRevokeResponseT_reg`);
- `etcdserverpb.LeaseTimeToLiveResponse` (`api/etcdserverpb/rpc.pb.go:2947`)
  to `pbLeaseTimeToLiveResponseT` (`PerTypeLease.lean`, `pbLeaseTimeToLiveResponseT_reg`);
- `etcdserverpb.LeaseLeasesResponse` (`api/etcdserverpb/rpc.pb.go:3107`)
  to `pbLeaseLeasesResponseT` (`PerTypeLease.lean`, `pbLeaseLeasesResponseT_reg`);
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueRT` (`PerTypeStringValue.lean`, `pbStringValueRT_repReg`).
- Maintenance's Defragment, HashKV, Alarm, MoveLeader and Status responses use the corresponding
  `etcd_dist` models in `MaintMsg.lean` (Status's in `InvStatusMsg.lean`).
- `etcdserverpb.AuthDisableResponse` (`api/etcdserverpb/rpc.pb.go:5346`)
  to `pbAuthDisableResponseT` (`PerTypeAuthAdmin.lean`, `pbAuthDisableResponseT_reg`);
- `etcdserverpb.AuthUserDeleteResponse` (`api/etcdserverpb/rpc.pb.go:5600`)
  to `pbAuthUserDeleteResponseT` (`PerTypeAuthAdmin.lean`, `pbAuthUserDeleteResponseT_reg`);
- `etcdserverpb.AuthUserChangePasswordResponse` (`api/etcdserverpb/rpc.pb.go:5644`)
  to `pbAuthUserChangePasswordResponseT` (`PerTypeAuthAdmin.lean`, `pbAuthUserChangePasswordResponseT_reg`);
- `etcdserverpb.AuthUserRevokeRoleResponse` (`api/etcdserverpb/rpc.pb.go:5732`)
  to `pbAuthUserRevokeRoleResponseT` (`PerTypeAuthAdmin.lean`, `pbAuthUserRevokeRoleResponseT_reg`);
- `etcdserverpb.AuthRoleRevokePermissionResponse` (`api/etcdserverpb/rpc.pb.go:6064`)
  to `pbAuthRoleRevokePermissionResponseT` (`PerTypeAuthAdmin.lean`, `pbAuthRoleRevokePermissionResponseT_reg`);
- `etcdserverpb.AuthRoleDeleteResponse` (`api/etcdserverpb/rpc.pb.go:5976`)
  to `pbAuthRoleDeleteResponseT` (`PerTypeAuthAdmin.lean`, `pbAuthRoleDeleteResponseT_reg`);
- `etcdserverpb.AuthUserGetResponse` (`api/etcdserverpb/rpc.pb.go`, its `AuthUserGetResponse` type)
  to `pbAuthUserGetResponseT` (`PerTypeAuthQuery.lean`, `pbAuthUserGetResponseT_reg`);
- `etcdserverpb.AuthUserListResponse` (`api/etcdserverpb/rpc.pb.go`, its `AuthUserListResponse` type)
  to `pbAuthUserListResponseT` (`PerTypeAuthQuery.lean`, `pbAuthUserListResponseT_reg`);
- `etcdserverpb.AuthRoleGetResponse` (`api/etcdserverpb/rpc.pb.go`, its `AuthRoleGetResponse` type)
  to `pbAuthRoleGetResponseT` (`PerTypeAuthQuery.lean`, `pbAuthRoleGetResponseT_reg`);
- `etcdserverpb.AuthRoleListResponse` (`api/etcdserverpb/rpc.pb.go`, its `AuthRoleListResponse` type)
  to `pbAuthRoleListResponseT` (`PerTypeAuthQuery.lean`, `pbAuthRoleListResponseT_reg`);
- `etcdserverpb.AuthStatusResponse` (`api/etcdserverpb/rpc.pb.go`, its `AuthStatusResponse` type)
  to `pbAuthStatusResponseT` (`PerTypeAuthQuery.lean`, `pbAuthStatusResponseT_reg`);
Each record's `RepSat` is proved beside its registration (Maintenance uses `MaintMsgSat.lean`). -/
def grpcRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty then
      some (pbAuthUserAddResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty then
      some (pbAuthUserGrantRoleResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty then
      some (pbAuthRoleAddResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty then
      some (pbAuthRoleGrantPermissionResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty then
      some (pbAuthEnableResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty then
      some (pbAuthenticateResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty then
      some (pbRangeResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty then
      some (pbDeleteRangeResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty then
      some (pbTxnResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty then
      some (pbCompactionResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty then
      some (pbLeaseGrantResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty then
      some (pbLeaseRevokeResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty then
      some (pbLeaseTimeToLiveResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty then
      some (pbLeaseLeasesResponseT (GF := GF) (hG := h) (sem := s))
    else if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueRT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty then
      some (etcd_dist.pbDefragmentResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty then
      some (etcd_dist.pbHashKVResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty then
      some (etcd_dist.pbAlarmResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty then
      some (pbAuthDisableResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty then
      some (pbAuthUserDeleteResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty then
      some (pbAuthUserChangePasswordResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty then
      some (pbAuthUserRevokeRoleResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty then
      some (pbAuthRoleRevokePermissionResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty then
      some (pbAuthRoleDeleteResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty then
      some (etcd_dist.pbMoveLeaderResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty then
      some (etcd_dist.pbStatusResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty then
      some (pbAuthUserGetResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty then
      some (pbAuthUserListResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse.ty then
      some (pbAuthRoleGetResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse.ty then
      some (pbAuthRoleListResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse.ty then
      some (pbAuthStatusResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty then
      some (etcd_dist.pbDowngradeResponseT (GF := GF) (hG := h) (sem := s))
    else none
  | _, _, _ => fun _ => none


/-- **The main tree's `streamReqModelOf`**: the one model of each Go type registered as
a stream's request (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueST` (`PerTypeStringValue.lean`, `pbStringValueST_reqReg`);
- `etcdserverpb.SnapshotRequest` to `pbSnapshotRequestT` (`PerTypeSnapshotLinked.lean`, `pbSnapshotRequestT_reg`).
Each record's `StreamMsgT.ReqSat` is proved beside it. -/
def streamReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueST (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty then
      some (pbSnapshotRequestT (GF := GF) (hG := h))
    else none
  | _, _, _ => fun _ => none


/-- **The main tree's `streamRepModelOf`**: the one model of each Go type registered as
a stream's reply (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueST` (`PerTypeStringValue.lean`, `pbStringValueST_repReg`);
- `etcdserverpb.WatchResponse` (`api/etcdserverpb/rpc.pb.go:2313`)
  to `v3rpc.pbWatchResponseT` (`PerTypeWatch.lean`, `v3rpc.pbWatchResponseT_reg`);
- `etcdserverpb.LeaseKeepAliveResponse` (`api/etcdserverpb/rpc.pb.go:2831`)
  to `pbLeaseKeepAliveResponseT` (`PerTypeLeaseKeepAlive.lean`, `pbLeaseKeepAliveResponseT_reg`);
- `etcdserverpb.RangeStreamResponse` (`api/etcdserverpb/rpc.pb.go`, its `RangeStreamResponse` type)
  to `v3rpc.pbRangeStreamResponseT` (`PerTypeRangeStream.lean`, `v3rpc.pbRangeStreamResponseT_reg`).
- `etcdserverpb.SnapshotResponse` to `pbSnapshotResponseT` (`PerTypeSnapshotLinked.lean`, `pbSnapshotResponseT_reg`).
Each record's `StreamMsgT.RepSat` is proved beside it. -/
def streamRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueST (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty then
      some (v3rpc.pbWatchResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse.ty then
      some (pbLeaseKeepAliveResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty then
      some (v3rpc.pbRangeStreamResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty then
      some (pbSnapshotResponseT (GF := GF) (hG := h))
    else none
  | _, _, _ => fun _ => none

end interp

section witness_none
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- `pbStringValueT_reqReg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbStringValueT_reqReg_witness :
    grpcReqModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthUserAddResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthUserAddResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty =
      some (pbAuthUserAddResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    ↓reduceIte]

/-- `pbAuthUserGrantRoleResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthUserGrantRoleResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty =
      some (pbAuthUserGrantRoleResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleAddResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthRoleAddResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty =
      some (pbAuthRoleAddResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleGrantPermissionResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthRoleGrantPermissionResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty =
      some (pbAuthRoleGrantPermissionResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthEnableResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthEnableResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty =
      some (pbAuthEnableResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthenticateResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthenticateResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty =
      some (pbAuthenticateResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbRangeResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbRangeResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty =
      some (pbRangeResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbDeleteRangeResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbDeleteRangeResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty =
      some (pbDeleteRangeResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbCompactionResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbCompactionResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty =
      some (pbCompactionResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseGrantResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbLeaseGrantResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty =
      some (pbLeaseGrantResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseRevokeResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbLeaseRevokeResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty =
      some (pbLeaseRevokeResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseTimeToLiveResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbLeaseTimeToLiveResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty =
      some (pbLeaseTimeToLiveResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseLeasesResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbLeaseLeasesResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty =
      some (pbLeaseLeasesResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbStringValueRT_repReg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbStringValueRT_repReg_witness :
    grpcRepModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueRT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbStringValueST_reqReg` with the registry read as `streamReqModelOf.interp`. -/
theorem pbStringValueST_reqReg_witness :
    streamReqModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueST (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    ↓reduceIte]

/-- `pbSnapshotRequestT_reg` with the registry read as `streamReqModelOf.interp`. -/
theorem pbSnapshotRequestT_reg_witness :
    streamReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty =
      some (pbSnapshotRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbStringValueST_repReg` with the registry read as `streamRepModelOf.interp`. -/
theorem pbStringValueST_repReg_witness :
    streamRepModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueST (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    ↓reduceIte]

/-- `v3rpc.pbWatchResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem v3rpc.pbWatchResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty =
      some (v3rpc.pbWatchResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseKeepAliveResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem pbLeaseKeepAliveResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse.ty =
      some (pbLeaseKeepAliveResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `v3rpc.pbRangeStreamResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem v3rpc.pbRangeStreamResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty =
      some (v3rpc.pbRangeStreamResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbSnapshotResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem pbSnapshotResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty =
      some (pbSnapshotResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbDefragmentResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty =
      some (etcd_dist.pbDefragmentResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbHashKVResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty =
      some (etcd_dist.pbHashKVResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbAlarmResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty =
      some (etcd_dist.pbAlarmResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthDisableResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty =
      some (pbAuthDisableResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthUserDeleteResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty =
      some (pbAuthUserDeleteResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthUserChangePasswordResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty =
      some (pbAuthUserChangePasswordResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthUserRevokeRoleResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty =
      some (pbAuthUserRevokeRoleResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthRoleRevokePermissionResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty =
      some (pbAuthRoleRevokePermissionResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthRoleDeleteResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty =
      some (pbAuthRoleDeleteResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbDowngradeRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty =
      some (etcd_dist.pbDowngradeRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]


theorem etcd_dist.pbMoveLeaderResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty =
      some (etcd_dist.pbMoveLeaderResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbStatusResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty =
      some (etcd_dist.pbStatusResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbDowngradeResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty =
      some (etcd_dist.pbDowngradeResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

end witness_none

section witness_client
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `pbTxnRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbTxnRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty =
      some (pbTxnRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbTxnResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbTxnResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty =
      some (pbTxnResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthUserGetResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthUserGetResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty =
      some (pbAuthUserGetResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthUserListResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthUserListResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty =
      some (pbAuthUserListResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleGetResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthRoleGetResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse.ty =
      some (pbAuthRoleGetResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleListResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthRoleListResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse.ty =
      some (pbAuthRoleListResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthStatusResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbAuthStatusResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse.ty =
      some (pbAuthStatusResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

end witness_client

end EtcdGrove
end Perennial

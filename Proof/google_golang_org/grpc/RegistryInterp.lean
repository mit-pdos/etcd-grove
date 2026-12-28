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
- `etcdserverpb.AuthUserAddRequest` (`api/etcdserverpb/rpc.pb.go:4657`)
  to `pbAuthUserAddRequestT` (`PerTypeAuth.lean`, `pbAuthUserAddRequestT_reg`);
- `etcdserverpb.AuthUserGrantRoleRequest` (`api/etcdserverpb/rpc.pb.go:4877`)
  to `pbAuthUserGrantRoleRequestT` (`PerTypeAuth.lean`, `pbAuthUserGrantRoleRequestT_reg`);
- `etcdserverpb.AuthRoleAddRequest` (`api/etcdserverpb/rpc.pb.go:4983`)
  to `pbAuthRoleAddRequestT` (`PerTypeAuth.lean`, `pbAuthRoleAddRequestT_reg`);
- `etcdserverpb.AuthRoleGrantPermissionRequest` (`api/etcdserverpb/rpc.pb.go:5188`)
  to `pbAuthRoleGrantPermissionRequestT` (`PerTypeAuth.lean`, `pbAuthRoleGrantPermissionRequestT_reg`);
- `etcdserverpb.AuthEnableRequest` (`api/etcdserverpb/rpc.pb.go:4497`)
  to `pbAuthEnableRequestT` (`PerTypeAuth.lean`, `pbAuthEnableRequestT_reg`);
- `etcdserverpb.AuthenticateRequest` (`api/etcdserverpb/rpc.pb.go:4605`)
  to `pbAuthenticateRequestT` (`PerTypeAuth.lean`, `pbAuthenticateRequestT_reg`);
- `etcdserverpb.PutRequest` (`api/etcdserverpb/rpc.pb.go:766`)
  to `pbPutRequestT` (`PerTypeKV.lean`, `pbPutRequestT_reg`);
- `etcdserverpb.RangeRequest` (`api/etcdserverpb/rpc.pb.go:523`)
  to `pbRangeRequestT` (`PerTypeKVRest.lean`, `pbRangeRequestT_reg`);
- `etcdserverpb.DeleteRangeRequest` (`api/etcdserverpb/rpc.pb.go:913`)
  to `pbDeleteRangeRequestT` (`PerTypeKVRest.lean`, `pbDeleteRangeRequestT_reg`);
- `etcdserverpb.CompactionRequest` (`api/etcdserverpb/rpc.pb.go:1594`)
  to `pbCompactionRequestT` (`PerTypeKVRest.lean`, `pbCompactionRequestT_reg`);
- `etcdserverpb.LeaseGrantRequest` (`api/etcdserverpb/rpc.pb.go:2431`)
  to `pbLeaseGrantRequestT` (`PerTypeLease.lean`, `pbLeaseGrantRequestT_reg`);
- `etcdserverpb.LeaseRevokeRequest` (`api/etcdserverpb/rpc.pb.go:2555`)
  to `pbLeaseRevokeRequestT` (`PerTypeLease.lean`, `pbLeaseRevokeRequestT_reg`);
- `etcdserverpb.LeaseTimeToLiveRequest` (`api/etcdserverpb/rpc.pb.go:2893`)
  to `pbLeaseTimeToLiveRequestT` (`PerTypeLease.lean`, `pbLeaseTimeToLiveRequestT_reg`);
- `etcdserverpb.LeaseLeasesRequest` (`api/etcdserverpb/rpc.pb.go:3027`)
  to `pbLeaseLeasesRequestT` (`PerTypeLease.lean`, `pbLeaseLeasesRequestT_reg`);
- `etcdserverpb.TxnRequest` (`api/etcdserverpb/rpc.pb.go:1462`)
  to `pbTxnRequestT` (`PerTypeTxn.lean`, `pbTxnRequestT_reg`);
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueT` (`PerTypeStringValue.lean`, `pbStringValueT_reqReg`).
- Maintenance's Defragment, HashKV, Alarm, MoveLeader and Status requests use the corresponding
  `etcd_dist` models in `MaintMsg.lean` (Status's in `InvStatusMsg.lean`).
- `etcdserverpb.AuthDisableRequest` (`api/etcdserverpb/rpc.pb.go:4533`)
  to `pbAuthDisableRequestT` (`PerTypeAuthAdmin.lean`, `pbAuthDisableRequestT_reg`);
- `etcdserverpb.AuthUserDeleteRequest` (`api/etcdserverpb/rpc.pb.go:4769`)
  to `pbAuthUserDeleteRequestT` (`PerTypeAuthAdmin.lean`, `pbAuthUserDeleteRequestT_reg`);
- `etcdserverpb.AuthUserChangePasswordRequest` (`api/etcdserverpb/rpc.pb.go:4814`)
  to `pbAuthUserChangePasswordRequestT` (`PerTypeAuthAdmin.lean`, `pbAuthUserChangePasswordRequestT_reg`);
- `etcdserverpb.AuthUserRevokeRoleRequest` (`api/etcdserverpb/rpc.pb.go:4931`)
  to `pbAuthUserRevokeRoleRequestT` (`PerTypeAuthAdmin.lean`, `pbAuthUserRevokeRoleRequestT_reg`);
- `etcdserverpb.AuthRoleRevokePermissionRequest` (`api/etcdserverpb/rpc.pb.go:5242`)
  to `pbAuthRoleRevokePermissionRequestT` (`PerTypeAuthAdmin.lean`, `pbAuthRoleRevokePermissionRequestT_reg`);
- `etcdserverpb.AuthRoleDeleteRequest` (`api/etcdserverpb/rpc.pb.go:5144`)
  to `pbAuthRoleDeleteRequestT` (`PerTypeAuthAdmin.lean`, `pbAuthRoleDeleteRequestT_reg`);
- `etcdserverpb.AuthUserGetRequest` (`api/etcdserverpb/rpc.pb.go`, its `AuthUserGetRequest` type)
  to `pbAuthUserGetRequestT` (`PerTypeAuthQuery.lean`, `pbAuthUserGetRequestT_reg`);
- `etcdserverpb.AuthUserListRequest` (`api/etcdserverpb/rpc.pb.go`, its `AuthUserListRequest` type)
  to `pbAuthUserListRequestT` (`PerTypeAuthQuery.lean`, `pbAuthUserListRequestT_reg`);
- `etcdserverpb.AuthRoleGetRequest` (`api/etcdserverpb/rpc.pb.go`, its `AuthRoleGetRequest` type)
  to `pbAuthRoleGetRequestT` (`PerTypeAuthQuery.lean`, `pbAuthRoleGetRequestT_reg`);
- `etcdserverpb.AuthRoleListRequest` (`api/etcdserverpb/rpc.pb.go`, its `AuthRoleListRequest` type)
  to `pbAuthRoleListRequestT` (`PerTypeAuthQuery.lean`, `pbAuthRoleListRequestT_reg`);
- `etcdserverpb.AuthStatusRequest` (`api/etcdserverpb/rpc.pb.go`, its `AuthStatusRequest` type)
  to `pbAuthStatusRequestT` (`PerTypeAuthQuery.lean`, `pbAuthStatusRequestT_reg`);
Each record's `ReqSat` is proved beside its registration (Maintenance uses `MaintMsgSat.lean`). -/
def grpcReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty then
      some (pbAuthUserAddRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty then
      some (pbAuthUserGrantRoleRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty then
      some (pbAuthRoleAddRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty then
      some (pbAuthRoleGrantPermissionRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty then
      some (pbAuthEnableRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty then
      some (pbAuthenticateRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty then
      some (pbPutRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty then
      some (pbRangeRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty then
      some (pbDeleteRangeRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty then
      some (pbCompactionRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty then
      some (pbLeaseGrantRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty then
      some (pbLeaseRevokeRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty then
      some (pbLeaseTimeToLiveRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty then
      some (pbLeaseLeasesRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty then
      some (pbTxnRequestT (GF := GF) (hG := h) (sem := s))
    else if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty then
      some (etcd_dist.pbDefragmentRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty then
      some (etcd_dist.pbHashKVRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty then
      some (etcd_dist.pbAlarmRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty then
      some (pbAuthDisableRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty then
      some (pbAuthUserDeleteRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty then
      some (pbAuthUserChangePasswordRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty then
      some (pbAuthUserRevokeRoleRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty then
      some (pbAuthRoleRevokePermissionRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty then
      some (pbAuthRoleDeleteRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty then
      some (etcd_dist.pbMoveLeaderRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty then
      some (etcd_dist.pbStatusRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty then
      some (pbAuthUserGetRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty then
      some (pbAuthUserListRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest.ty then
      some (pbAuthRoleGetRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest.ty then
      some (pbAuthRoleListRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest.ty then
      some (pbAuthStatusRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty then
      some (etcd_dist.pbDowngradeRequestT (GF := GF) (hG := h) (sem := s))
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
- `etcdserverpb.PutResponse` (`api/etcdserverpb/rpc.pb.go:860`)
  to `pbPutResponseT` (`PerTypeKVRest.lean`, `pbPutResponseT_reg`);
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
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty then
      some (pbPutResponseT (GF := GF) (hG := h) (sem := s))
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
- `etcdserverpb.WatchRequest` (`api/etcdserverpb/rpc.pb.go:2010`)
  to `v3rpc.pbWatchRequestT` (`PerTypeWatch.lean`, `v3rpc.pbWatchRequestT_reg`);
- `etcdserverpb.LeaseKeepAliveRequest` (`api/etcdserverpb/rpc.pb.go:2786`)
  to `pbLeaseKeepAliveRequestT` (`PerTypeLeaseKeepAlive.lean`, `pbLeaseKeepAliveRequestT_reg`);
- `etcdserverpb.RangeRequest` (`api/etcdserverpb/rpc.pb.go`, its `RangeRequest` type)
  to `v3rpc.pbRangeRequestST` (`PerTypeRangeStream.lean`, `v3rpc.pbRangeRequestST_reg`).
- `etcdserverpb.SnapshotRequest` to `pbSnapshotRequestT` (`PerTypeSnapshotLinked.lean`, `pbSnapshotRequestT_reg`).
Each record's `StreamMsgT.ReqSat` is proved beside it. -/
def streamReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueST (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty then
      some (v3rpc.pbWatchRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest.ty then
      some (pbLeaseKeepAliveRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty then
      some (v3rpc.pbRangeRequestST (GF := GF) (hG := h) (sem := s))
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


/-- `pbAuthUserAddRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthUserAddRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty =
      some (pbAuthUserAddRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    ↓reduceIte]

/-- `pbAuthUserGrantRoleRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthUserGrantRoleRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty =
      some (pbAuthUserGrantRoleRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleAddRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthRoleAddRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty =
      some (pbAuthRoleAddRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleGrantPermissionRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthRoleGrantPermissionRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty =
      some (pbAuthRoleGrantPermissionRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthEnableRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthEnableRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty =
      some (pbAuthEnableRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthenticateRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthenticateRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty =
      some (pbAuthenticateRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbPutRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbPutRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty =
      some (pbPutRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbRangeRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbRangeRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty =
      some (pbRangeRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbDeleteRangeRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbDeleteRangeRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty =
      some (pbDeleteRangeRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbCompactionRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbCompactionRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty =
      some (pbCompactionRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseGrantRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbLeaseGrantRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty =
      some (pbLeaseGrantRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseRevokeRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbLeaseRevokeRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty =
      some (pbLeaseRevokeRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseTimeToLiveRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbLeaseTimeToLiveRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty =
      some (pbLeaseTimeToLiveRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseLeasesRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbLeaseLeasesRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty =
      some (pbLeaseLeasesRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbStringValueT_reqReg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbStringValueT_reqReg_witness :
    grpcReqModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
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

/-- `pbPutResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbPutResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty =
      some (pbPutResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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

/-- `v3rpc.pbWatchRequestT_reg` with the registry read as `streamReqModelOf.interp`. -/
theorem v3rpc.pbWatchRequestT_reg_witness :
    streamReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty =
      some (v3rpc.pbWatchRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbLeaseKeepAliveRequestT_reg` with the registry read as `streamReqModelOf.interp`. -/
theorem pbLeaseKeepAliveRequestT_reg_witness :
    streamReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest.ty =
      some (pbLeaseKeepAliveRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `v3rpc.pbRangeRequestST_reg` with the registry read as `streamReqModelOf.interp`. -/
theorem v3rpc.pbRangeRequestST_reg_witness :
    streamReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty =
      some (v3rpc.pbRangeRequestST (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbSnapshotRequestT_reg` with the registry read as `streamReqModelOf.interp`. -/
theorem pbSnapshotRequestT_reg_witness :
    streamReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty =
      some (pbSnapshotRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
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

theorem etcd_dist.pbDefragmentRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty =
      some (etcd_dist.pbDefragmentRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbHashKVRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty =
      some (etcd_dist.pbHashKVRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbAlarmRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty =
      some (etcd_dist.pbAlarmRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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

theorem pbAuthDisableRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty =
      some (pbAuthDisableRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthUserDeleteRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty =
      some (pbAuthUserDeleteRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthUserChangePasswordRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty =
      some (pbAuthUserChangePasswordRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthUserRevokeRoleRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty =
      some (pbAuthUserRevokeRoleRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthRoleRevokePermissionRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty =
      some (pbAuthRoleRevokePermissionRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem pbAuthRoleDeleteRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty =
      some (pbAuthRoleDeleteRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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

theorem etcd_dist.pbMoveLeaderRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty =
      some (etcd_dist.pbMoveLeaderRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbStatusRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty =
      some (etcd_dist.pbStatusRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbDowngradeRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty =
      some (etcd_dist.pbDowngradeRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthUserGetRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthUserGetRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty =
      some (pbAuthUserGetRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthUserListRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthUserListRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty =
      some (pbAuthUserListRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleGetRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthRoleGetRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest.ty =
      some (pbAuthRoleGetRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthRoleListRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthRoleListRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest.ty =
      some (pbAuthRoleListRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbAuthStatusRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbAuthStatusRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest.ty =
      some (pbAuthStatusRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1,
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

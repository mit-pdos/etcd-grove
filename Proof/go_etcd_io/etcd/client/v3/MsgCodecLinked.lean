/-
**etcd's message models that are protobuf's codec** (K-a2, 2026-12-28): what grpc's contracts ask of a message
model (`grpcReqOk`, `grpcRepOk`), proved from the types' `PbModel*` methods (`PbCodecOk`, `PbOwnedOk`,
`PbExactOk`) and the models' bridges to them (`..._codecAt`). Until then each was a registration axiom
(`pb..T_reg`); the types still registered keep theirs (`PerType*.lean`). Then etcd's table (`etcdTys`), a method's
entry from its two models. A linking module.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.GrpcTys
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodecOkLinked
public import Proof.go_etcd_io.etcd.client.v3.KVRespCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PerTypeLeaseKeepAlive
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveReqCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeRangeStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchCodecOkLinked
public import Proof.go_etcd_io.etcd.client.v3.AuthReqMCodec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintReqCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthAdmin
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthQuery

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **grpc may use `pbPutRequestT` for a `PutRequest`**: it is protobuf's codec. -/
theorem pbPutRequestT_ok : grpcReqOk (pbPutRequestT (GF := GF)) :=
  .of_exact pbPutReqC pbPutReqO (pbgen_etcdserverpb_PutRequest go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1) pbPutRequestT_reqSat.1
    pbPutReqC_codecOk_linked pbPutReqC_ownedOk_linked pbPutReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbPutRequestU_codecAt (fun l c => putReqOwnC_freeze l c ⊤)))

/-- **grpc may use `pbPutResponseT` for a `PutResponse`**: it is protobuf's codec. -/
theorem pbPutResponseT_ok : grpcRepOk (pbPutResponseT (GF := GF)) :=
  .of_exact pbPutRespC pbPutRespO (pbgen_etcdserverpb_PutResponse go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1) pbPutResponseT_repSat.1
    pbPutRespC_codecOk_linked pbPutRespC_ownedOk_linked pbPutRespC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbPutResponse_codecAt)

/-- **grpc may use `pbAuthEnableRequestT` for a `AuthEnableRequest`**: it is protobuf's codec. -/
theorem pbAuthEnableRequestT_ok : grpcReqOk (pbAuthEnableRequestT (GF := GF)) :=
  .of_exact pbAuthEnableReqC pbAuthEnableReqO (pbgen_etcdserverpb_AuthEnableRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest.ty.eq_1) pbAuthEnableRequestT_reqSat.1
    pbAuthEnableReqC_codecOk_linked pbAuthEnableReqC_ownedOk_linked pbAuthEnableReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthEnableRequestU_codecAt (fun l c => authEnableReqOwnC_freeze l c ⊤)))

/-- **grpc may use `pbAuthUserGrantRoleRequestT` for a `AuthUserGrantRoleRequest`**: it is protobuf's codec. -/
theorem pbAuthUserGrantRoleRequestT_ok : grpcReqOk (pbAuthUserGrantRoleRequestT (GF := GF)) :=
  .of_exact pbAuthUserGrantRoleReqC pbAuthUserGrantRoleReqO (pbgen_etcdserverpb_AuthUserGrantRoleRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest.ty.eq_1) pbAuthUserGrantRoleRequestT_reqSat.1
    pbAuthUserGrantRoleReqC_codecOk_linked pbAuthUserGrantRoleReqC_ownedOk_linked pbAuthUserGrantRoleReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthUserGrantRoleRequestU_codecAt (fun l c => authUserGrantRoleReqOwnC_freeze l c ⊤)))

/-- **grpc may use `pbAuthRoleAddRequestT` for a `AuthRoleAddRequest`**: it is protobuf's codec. -/
theorem pbAuthRoleAddRequestT_ok : grpcReqOk (pbAuthRoleAddRequestT (GF := GF)) :=
  .of_exact pbAuthRoleAddReqC pbAuthRoleAddReqO (pbgen_etcdserverpb_AuthRoleAddRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest.ty.eq_1) pbAuthRoleAddRequestT_reqSat.1
    pbAuthRoleAddReqC_codecOk_linked pbAuthRoleAddReqC_ownedOk_linked pbAuthRoleAddReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthRoleAddRequestU_codecAt (fun l c => authRoleAddReqOwnC_freeze l c ⊤)))

/-- **grpc may use `pbAuthRoleGrantPermissionRequestT` for a `AuthRoleGrantPermissionRequest`**: it is protobuf's codec. -/
theorem pbAuthRoleGrantPermissionRequestT_ok : grpcReqOk (pbAuthRoleGrantPermissionRequestT (GF := GF)) :=
  .of_exact pbAuthRoleGrantPermissionReqC pbAuthRoleGrantPermissionReqO (pbgen_etcdserverpb_AuthRoleGrantPermissionRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest.ty.eq_1) pbAuthRoleGrantPermissionRequestT_reqSat.1
    pbAuthRoleGrantPermissionReqC_codecOk_linked pbAuthRoleGrantPermissionReqC_ownedOk_linked pbAuthRoleGrantPermissionReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthRoleGrantPermissionRequestU_codecAt (fun l c => authRoleGrantPermissionReqOwnC_freeze l c ⊤)))

/-- **grpc may use `pbAuthUserAddRequestT` for a `AuthUserAddRequest`**: it is protobuf's codec. -/
theorem pbAuthUserAddRequestT_ok : grpcReqOk (pbAuthUserAddRequestT (GF := GF)) :=
  .of_exact pbAuthUserAddReqC pbAuthUserAddReqO (pbgen_etcdserverpb_AuthUserAddRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest.ty.eq_1) pbAuthUserAddRequestT_reqSat.1
    pbAuthUserAddReqC_codecOk_linked pbAuthUserAddReqC_ownedOk_linked pbAuthUserAddReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbAuthUserAddRequestU_codecAt)

/-- **grpc may use `pbLeaseGrantRequestT` for a `LeaseGrantRequest`**: it is protobuf's codec. -/
theorem pbLeaseGrantRequestT_ok : grpcReqOk (pbLeaseGrantRequestT (GF := GF)) :=
  .of_exact pbLeaseGrantReqC pbLeaseGrantReqO (pbgen_etcdserverpb_LeaseGrantRequest go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest.ty.eq_1) pbLeaseGrantRequestT_reqSat.1
    pbLeaseGrantReqC_codecOk_linked pbLeaseGrantReqC_ownedOk_linked pbLeaseGrantReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbLeaseGrantRequestU_codecAt)

/-- **grpc may use `pbLeaseRevokeRequestT` for a `LeaseRevokeRequest`**: it is protobuf's codec. -/
theorem pbLeaseRevokeRequestT_ok : grpcReqOk (pbLeaseRevokeRequestT (GF := GF)) :=
  .of_exact pbLeaseRevokeReqC pbLeaseRevokeReqO (pbgen_etcdserverpb_LeaseRevokeRequest go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest.ty.eq_1) pbLeaseRevokeRequestT_reqSat.1
    pbLeaseRevokeReqC_codecOk_linked pbLeaseRevokeReqC_ownedOk_linked pbLeaseRevokeReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbLeaseRevokeRequestU_codecAt (fun l c => leaseRevokeReqOwnC_freeze l c ⊤)))

/-- **grpc may use `pbDeleteRangeRequestT` for a `DeleteRangeRequest`**: it is protobuf's codec. -/
theorem pbDeleteRangeRequestT_ok : grpcReqOk (pbDeleteRangeRequestT (GF := GF)) :=
  .of_exact pbDelRangeReqC pbDelRangeReqO (pbgen_etcdserverpb_DeleteRangeRequest go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.ty.eq_1) pbDeleteRangeRequestT_reqSat.1
    pbDelRangeReqC_codecOk_linked pbDelRangeReqC_ownedOk_linked pbDelRangeReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbDeleteRangeRequestU_codecAt (fun l c => delRangeReqDecC_freeze l c ⊤)))

/-- **grpc may use `pbCompactionRequestT` for a `CompactionRequest`**: it is protobuf's codec. -/
theorem pbCompactionRequestT_ok : grpcReqOk (pbCompactionRequestT (GF := GF)) :=
  .of_exact pbCompactReqC pbCompactReqO (pbgen_etcdserverpb_CompactionRequest go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest.ty.eq_1) pbCompactionRequestT_reqSat.1
    pbCompactReqC_codecOk_linked pbCompactReqC_ownedOk_linked pbCompactReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbCompactionRequestU_codecAt)

/-- **grpc may use `pbRangeRequestT` for a `RangeRequest`**: it is protobuf's codec. -/
theorem pbRangeRequestT_ok : grpcReqOk (pbRangeRequestT (GF := GF)) :=
  .of_exact pbRangeReqC pbRangeReqO (pbgen_etcdserverpb_RangeRequest go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1) pbRangeRequestT_reqSat.1
    pbRangeReqC_codecOk_linked pbRangeReqC_ownedOk_linked pbRangeReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbRangeRequestU_codecAt (fun l c => rangeReqDecC_freeze l c ⊤)))

/-- **grpc may use `pbAuthenticateRequestT` for a `AuthenticateRequest`**: it is protobuf's codec. -/
theorem pbAuthenticateRequestT_ok : grpcReqOk (pbAuthenticateRequestT (GF := GF)) :=
  .of_exact pbAuthenticateReqC pbAuthenticateReqO (pbgen_etcdserverpb_AuthenticateRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest.ty.eq_1) pbAuthenticateRequestT_reqSat.1
    pbAuthenticateReqC_codecOk_linked pbAuthenticateReqC_ownedOk_linked pbAuthenticateReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthenticateRequestU_codecAt))

/-- **grpc may use `pbLeaseTimeToLiveRequestT` for a `LeaseTimeToLiveRequest`**: it is protobuf's codec. -/
theorem pbLeaseTimeToLiveRequestT_ok : grpcReqOk (pbLeaseTimeToLiveRequestT (GF := GF)) :=
  .of_exact pbLeaseTTLReqC pbLeaseTTLReqO (pbgen_etcdserverpb_LeaseTimeToLiveRequest go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest.ty.eq_1) pbLeaseTimeToLiveRequestT_reqSat.1
    pbLeaseTTLReqC_codecOk_linked pbLeaseTTLReqC_ownedOk_linked pbLeaseTTLReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbLeaseTimeToLiveRequestU_codecAt))

/-- **grpc may use `pbLeaseLeasesRequestT` for a `LeaseLeasesRequest`**: it is protobuf's codec. -/
theorem pbLeaseLeasesRequestT_ok : grpcReqOk (pbLeaseLeasesRequestT (GF := GF)) :=
  .of_exact pbLeaseLeasesReqC pbLeaseLeasesReqO (pbgen_etcdserverpb_LeaseLeasesRequest go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest.ty.eq_1) pbLeaseLeasesRequestT_reqSat.1
    pbLeaseLeasesReqC_codecOk_linked pbLeaseLeasesReqC_ownedOk_linked pbLeaseLeasesReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbLeaseLeasesRequestU_codecAt))

/-- **grpc may use `v3rpc.pbRangeRequestST` for a `RangeRequest` on a stream**: it is protobuf's codec. -/
theorem v3rpc.pbRangeRequestST_ok : streamReqOk (v3rpc.pbRangeRequestST (GF := GF)) :=
  .of_exact pbRangeReqC pbRangeReqO (pbgen_etcdserverpb_RangeRequest go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.ty.eq_1) v3rpc.pbRangeRequestST_reqSat.1
    pbRangeReqC_codecOk_linked pbRangeReqC_ownedOk_linked pbRangeReqC_exactOk_linked
    (StreamMsg.codecAtW_of_codecAtE (v3rpc.pbRangeRequestS_codecAt (fun l c => rangeReqDecC_freeze l c ⊤)))

/-- **grpc may use `pbLeaseKeepAliveRequestT` for a `LeaseKeepAliveRequest` on a stream**: it is protobuf's codec. -/
theorem pbLeaseKeepAliveRequestT_ok : streamReqOk (pbLeaseKeepAliveRequestT (GF := GF)) :=
  .of_exact pbLeaseKeepAliveReqC pbLeaseKeepAliveReqO (pbgen_etcdserverpb_LeaseKeepAliveRequest go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest.ty.eq_1) pbLeaseKeepAliveRequestT_reqSat.1
    pbLeaseKeepAliveReqC_codecOk_linked pbLeaseKeepAliveReqC_ownedOk_linked pbLeaseKeepAliveReqC_exactOk_linked
    pbLeaseKeepAliveRequestU_codecAtW

/-- What a stream's decode may fill is any `WatchRequest` struct (`OwnAny`, a conjunct of `StreamMsg.CodecOk`; #102
8150727281): shown here from the struct itself. -/
theorem v3rpc.pbWatchRequestT_ownAny :
    OwnAny (v3rpc.pbWatchRequestT (GF := GF)).ty (v3rpc.pbWatchRequestT (GF := GF)).own :=
  ⟨etcdserverpb.WatchRequest, inferInstance, inferInstance,
    (inferInstance : IntoValTyped etcdserverpb.WatchRequest etcdserverpb.WatchRequest.ty), fun _ => .rfl⟩

/-- **grpc may use `v3rpc.pbWatchRequestT` for a `WatchRequest` on a stream**: it is protobuf's codec. -/
theorem v3rpc.pbWatchRequestT_ok : streamReqOk (v3rpc.pbWatchRequestT (GF := GF)) :=
  .of_exact pbWatchReqC pbWatchReqO (pbgen_etcdserverpb_WatchRequest go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty.eq_1) v3rpc.pbWatchRequestT_ownAny
    pbWatchReqC_codecOk_linked pbWatchReqC_ownedOk_linked pbWatchReqC_exactOk_linked
    v3rpc.pbWatchRequestU_codecAtW

/-- **grpc may use `etcd_dist.pbDefragmentRequestT` for a `DefragmentRequest`**: it is protobuf's codec. -/
theorem etcd_dist.pbDefragmentRequestT_ok : grpcReqOk (etcd_dist.pbDefragmentRequestT (GF := GF)) :=
  .of_exact pbDefragReqC pbDefragReqO (pbgen_etcdserverpb_DefragmentRequest go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest.ty.eq_1) etcd_dist.pbDefragmentRequestT_reqSat.1
    pbDefragReqC_codecOk_linked pbDefragReqC_ownedOk_linked pbDefragReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (etcd_dist.pbDefragmentRequest_codecAt))

/-- **grpc may use `etcd_dist.pbHashKVRequestT` for a `HashKVRequest`**: it is protobuf's codec. -/
theorem etcd_dist.pbHashKVRequestT_ok : grpcReqOk (etcd_dist.pbHashKVRequestT (GF := GF)) :=
  .of_exact pbHashKVReqC pbHashKVReqO (pbgen_etcdserverpb_HashKVRequest go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty.eq_1) etcd_dist.pbHashKVRequestT_reqSat.1
    pbHashKVReqC_codecOk_linked pbHashKVReqC_ownedOk_linked pbHashKVReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (etcd_dist.pbHashKVRequest_codecAt))

/-- **grpc may use `etcd_dist.pbAlarmRequestT` for a `AlarmRequest`**: it is protobuf's codec. -/
theorem etcd_dist.pbAlarmRequestT_ok : grpcReqOk (etcd_dist.pbAlarmRequestT (GF := GF)) :=
  .of_exact pbAlarmReqC pbAlarmReqO (pbgen_etcdserverpb_AlarmRequest go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest.ty.eq_1) etcd_dist.pbAlarmRequestT_reqSat.1
    pbAlarmReqC_codecOk_linked pbAlarmReqC_ownedOk_linked pbAlarmReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (etcd_dist.pbAlarmRequest_codecAt))

/-- **grpc may use `etcd_dist.pbMoveLeaderRequestT` for a `MoveLeaderRequest`**: it is protobuf's codec. -/
theorem etcd_dist.pbMoveLeaderRequestT_ok : grpcReqOk (etcd_dist.pbMoveLeaderRequestT (GF := GF)) :=
  .of_exact pbMoveLeaderReqC pbMoveLeaderReqO (pbgen_etcdserverpb_MoveLeaderRequest go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest.ty.eq_1) etcd_dist.pbMoveLeaderRequestT_reqSat.1
    pbMoveLeaderReqC_codecOk_linked pbMoveLeaderReqC_ownedOk_linked pbMoveLeaderReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (etcd_dist.pbMoveLeaderRequest_codecAt))

/-- **grpc may use `etcd_dist.pbStatusRequestT` for a `StatusRequest`**: it is protobuf's codec. -/
theorem etcd_dist.pbStatusRequestT_ok : grpcReqOk (etcd_dist.pbStatusRequestT (GF := GF)) :=
  .of_exact pbStatusReqC pbStatusReqO (pbgen_etcdserverpb_StatusRequest go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty.eq_1) etcd_dist.pbStatusRequestT_reqSat.1
    pbStatusReqC_codecOk_linked pbStatusReqC_ownedOk_linked pbStatusReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (etcd_dist.pbStatusRequest_codecAt))

/-- **grpc may use `pbAuthDisableRequestT` for a `AuthDisableRequest`**: it is protobuf's codec. -/
theorem pbAuthDisableRequestT_ok : grpcReqOk (pbAuthDisableRequestT (GF := GF)) :=
  .of_exact pbAuthDisableReqC pbAuthDisableReqO (pbgen_etcdserverpb_AuthDisableRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest.ty.eq_1) pbAuthDisableRequestT_reqSat.1
    pbAuthDisableReqC_codecOk_linked pbAuthDisableReqC_ownedOk_linked pbAuthDisableReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthDisableRequest_codecAt))

/-- **grpc may use `pbAuthUserDeleteRequestT` for a `AuthUserDeleteRequest`**: it is protobuf's codec. -/
theorem pbAuthUserDeleteRequestT_ok : grpcReqOk (pbAuthUserDeleteRequestT (GF := GF)) :=
  .of_exact pbAuthUserDeleteReqC pbAuthUserDeleteReqO (pbgen_etcdserverpb_AuthUserDeleteRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest.ty.eq_1) pbAuthUserDeleteRequestT_reqSat.1
    pbAuthUserDeleteReqC_codecOk_linked pbAuthUserDeleteReqC_ownedOk_linked pbAuthUserDeleteReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthUserDeleteRequest_codecAt))

/-- **grpc may use `pbAuthUserChangePasswordRequestT` for a `AuthUserChangePasswordRequest`**: it is protobuf's codec. -/
theorem pbAuthUserChangePasswordRequestT_ok : grpcReqOk (pbAuthUserChangePasswordRequestT (GF := GF)) :=
  .of_exact pbAuthUserChangePasswordReqC pbAuthUserChangePasswordReqO (pbgen_etcdserverpb_AuthUserChangePasswordRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest.ty.eq_1) pbAuthUserChangePasswordRequestT_reqSat.1
    pbAuthUserChangePasswordReqC_codecOk_linked pbAuthUserChangePasswordReqC_ownedOk_linked pbAuthUserChangePasswordReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthUserChangePasswordRequest_codecAt))

/-- **grpc may use `pbAuthUserRevokeRoleRequestT` for a `AuthUserRevokeRoleRequest`**: it is protobuf's codec. -/
theorem pbAuthUserRevokeRoleRequestT_ok : grpcReqOk (pbAuthUserRevokeRoleRequestT (GF := GF)) :=
  .of_exact pbAuthUserRevokeRoleReqC pbAuthUserRevokeRoleReqO (pbgen_etcdserverpb_AuthUserRevokeRoleRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest.ty.eq_1) pbAuthUserRevokeRoleRequestT_reqSat.1
    pbAuthUserRevokeRoleReqC_codecOk_linked pbAuthUserRevokeRoleReqC_ownedOk_linked pbAuthUserRevokeRoleReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthUserRevokeRoleRequest_codecAt))

/-- **grpc may use `pbAuthRoleRevokePermissionRequestT` for a `AuthRoleRevokePermissionRequest`**: it is protobuf's codec. -/
theorem pbAuthRoleRevokePermissionRequestT_ok : grpcReqOk (pbAuthRoleRevokePermissionRequestT (GF := GF)) :=
  .of_exact pbAuthRoleRevokePermissionReqC pbAuthRoleRevokePermissionReqO (pbgen_etcdserverpb_AuthRoleRevokePermissionRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest.ty.eq_1) pbAuthRoleRevokePermissionRequestT_reqSat.1
    pbAuthRoleRevokePermissionReqC_codecOk_linked pbAuthRoleRevokePermissionReqC_ownedOk_linked pbAuthRoleRevokePermissionReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthRoleRevokePermissionRequest_codecAt))

/-- **grpc may use `pbAuthRoleDeleteRequestT` for a `AuthRoleDeleteRequest`**: it is protobuf's codec. -/
theorem pbAuthRoleDeleteRequestT_ok : grpcReqOk (pbAuthRoleDeleteRequestT (GF := GF)) :=
  .of_exact pbAuthRoleDeleteReqC pbAuthRoleDeleteReqO (pbgen_etcdserverpb_AuthRoleDeleteRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest.ty.eq_1) pbAuthRoleDeleteRequestT_reqSat.1
    pbAuthRoleDeleteReqC_codecOk_linked pbAuthRoleDeleteReqC_ownedOk_linked pbAuthRoleDeleteReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthRoleDeleteRequest_codecAt))

/-- **grpc may use `pbAuthUserGetRequestT` for a `AuthUserGetRequest`**: it is protobuf's codec. -/
theorem pbAuthUserGetRequestT_ok : grpcReqOk (pbAuthUserGetRequestT (GF := GF)) :=
  .of_exact pbAuthUserGetReqC pbAuthUserGetReqO (pbgen_etcdserverpb_AuthUserGetRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest.ty.eq_1) pbAuthUserGetRequestT_reqSat.1
    pbAuthUserGetReqC_codecOk_linked pbAuthUserGetReqC_ownedOk_linked pbAuthUserGetReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthUserGetRequest_codecAt))

/-- **grpc may use `pbAuthUserListRequestT` for a `AuthUserListRequest`**: it is protobuf's codec. -/
theorem pbAuthUserListRequestT_ok : grpcReqOk (pbAuthUserListRequestT (GF := GF)) :=
  .of_exact pbAuthUserListReqC pbAuthUserListReqO (pbgen_etcdserverpb_AuthUserListRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest.ty.eq_1) pbAuthUserListRequestT_reqSat.1
    pbAuthUserListReqC_codecOk_linked pbAuthUserListReqC_ownedOk_linked pbAuthUserListReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthUserListRequest_codecAt))

/-- **grpc may use `pbAuthRoleGetRequestT` for a `AuthRoleGetRequest`**: it is protobuf's codec. -/
theorem pbAuthRoleGetRequestT_ok : grpcReqOk (pbAuthRoleGetRequestT (GF := GF)) :=
  .of_exact pbAuthRoleGetReqC pbAuthRoleGetReqO (pbgen_etcdserverpb_AuthRoleGetRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest.ty.eq_1) pbAuthRoleGetRequestT_reqSat.1
    pbAuthRoleGetReqC_codecOk_linked pbAuthRoleGetReqC_ownedOk_linked pbAuthRoleGetReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthRoleGetRequest_codecAt))

/-- **grpc may use `pbAuthRoleListRequestT` for a `AuthRoleListRequest`**: it is protobuf's codec. -/
theorem pbAuthRoleListRequestT_ok : grpcReqOk (pbAuthRoleListRequestT (GF := GF)) :=
  .of_exact pbAuthRoleListReqC pbAuthRoleListReqO (pbgen_etcdserverpb_AuthRoleListRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest.ty.eq_1) pbAuthRoleListRequestT_reqSat.1
    pbAuthRoleListReqC_codecOk_linked pbAuthRoleListReqC_ownedOk_linked pbAuthRoleListReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthRoleListRequest_codecAt))

/-- **grpc may use `pbAuthStatusRequestT` for a `AuthStatusRequest`**: it is protobuf's codec. -/
theorem pbAuthStatusRequestT_ok : grpcReqOk (pbAuthStatusRequestT (GF := GF)) :=
  .of_exact pbAuthStatusReqC pbAuthStatusReqO (pbgen_etcdserverpb_AuthStatusRequest go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest.ty.eq_1) pbAuthStatusRequestT_reqSat.1
    pbAuthStatusReqC_codecOk_linked pbAuthStatusReqC_ownedOk_linked pbAuthStatusReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbAuthStatusRequest_codecAt))

/-- `Put`'s entry of etcd's table. -/
@[simp] theorem etcdTys_put :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Put" = some (pbPutRequestT, pbPutResponseT) :=
  etcdTys_put_of pbPutRequestT_ok pbPutResponseT_ok

/-- `Range`'s entry of etcd's table. -/
@[simp] theorem etcdTys_range :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Range" = some (pbRangeRequestT, pbRangeResponseT) :=
  etcdTys_range_of pbRangeRequestT_ok pbRangeResponseT_ok

/-- `DeleteRange`'s entry of etcd's table. -/
@[simp] theorem etcdTys_deleteRange :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/DeleteRange" = some (pbDeleteRangeRequestT, pbDeleteRangeResponseT) :=
  etcdTys_deleteRange_of pbDeleteRangeRequestT_ok pbDeleteRangeResponseT_ok

/-- `Txn`'s entry of etcd's table. -/
@[simp] theorem etcdTys_txn :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Txn" = some (pbTxnRequestT, pbTxnResponseT) :=
  etcdTys_txn_of pbTxnRequestT_ok pbTxnResponseT_ok

/-- `Compact`'s entry of etcd's table. -/
@[simp] theorem etcdTys_compact :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Compact" = some (pbCompactionRequestT, pbCompactionResponseT) :=
  etcdTys_compact_of pbCompactionRequestT_ok pbCompactionResponseT_ok

/-- `LeaseGrant`'s entry of etcd's table. -/
@[simp] theorem etcdTys_leaseGrant :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseGrant" = some (pbLeaseGrantRequestT, pbLeaseGrantResponseT) :=
  etcdTys_leaseGrant_of pbLeaseGrantRequestT_ok pbLeaseGrantResponseT_ok

/-- `LeaseRevoke`'s entry of etcd's table. -/
@[simp] theorem etcdTys_leaseRevoke :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseRevoke" = some (pbLeaseRevokeRequestT, pbLeaseRevokeResponseT) :=
  etcdTys_leaseRevoke_of pbLeaseRevokeRequestT_ok pbLeaseRevokeResponseT_ok

/-- `LeaseTimeToLive`'s entry of etcd's table. -/
@[simp] theorem etcdTys_leaseTimeToLive :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseTimeToLive" = some (pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT) :=
  etcdTys_leaseTimeToLive_of pbLeaseTimeToLiveRequestT_ok pbLeaseTimeToLiveResponseT_ok

/-- `LeaseLeases`'s entry of etcd's table. -/
@[simp] theorem etcdTys_leaseLeases :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseLeases" = some (pbLeaseLeasesRequestT, pbLeaseLeasesResponseT) :=
  etcdTys_leaseLeases_of pbLeaseLeasesRequestT_ok pbLeaseLeasesResponseT_ok

/-- `UserAdd`'s entry of etcd's table. -/
@[simp] theorem etcdTys_userAdd :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/UserAdd" = some (pbAuthUserAddRequestT, pbAuthUserAddResponseT) :=
  etcdTys_userAdd_of pbAuthUserAddRequestT_ok pbAuthUserAddResponseT_ok

/-- `UserGrantRole`'s entry of etcd's table. -/
@[simp] theorem etcdTys_userGrantRole :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/UserGrantRole" = some (pbAuthUserGrantRoleRequestT, pbAuthUserGrantRoleResponseT) :=
  etcdTys_userGrantRole_of pbAuthUserGrantRoleRequestT_ok pbAuthUserGrantRoleResponseT_ok

/-- `RoleAdd`'s entry of etcd's table. -/
@[simp] theorem etcdTys_roleAdd :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/RoleAdd" = some (pbAuthRoleAddRequestT, pbAuthRoleAddResponseT) :=
  etcdTys_roleAdd_of pbAuthRoleAddRequestT_ok pbAuthRoleAddResponseT_ok

/-- `RoleGrantPermission`'s entry of etcd's table. -/
@[simp] theorem etcdTys_roleGrantPermission :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/RoleGrantPermission" = some (pbAuthRoleGrantPermissionRequestT, pbAuthRoleGrantPermissionResponseT) :=
  etcdTys_roleGrantPermission_of pbAuthRoleGrantPermissionRequestT_ok pbAuthRoleGrantPermissionResponseT_ok

/-- `AuthEnable`'s entry of etcd's table. -/
@[simp] theorem etcdTys_authEnable :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/AuthEnable" = some (pbAuthEnableRequestT, pbAuthEnableResponseT) :=
  etcdTys_authEnable_of pbAuthEnableRequestT_ok pbAuthEnableResponseT_ok

/-- `Authenticate`'s entry of etcd's table. -/
@[simp] theorem etcdTys_authenticate :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/Authenticate" = some (pbAuthenticateRequestT, pbAuthenticateResponseT) :=
  etcdTys_authenticate_of pbAuthenticateRequestT_ok pbAuthenticateResponseT_ok

end linked

-- the axioms of the check: Lean's only
#print axioms pbPutRequestT_ok
#print axioms pbPutResponseT_ok
#print axioms pbDeleteRangeRequestT_ok
#print axioms pbCompactionRequestT_ok
#print axioms pbLeaseGrantRequestT_ok
#print axioms pbLeaseRevokeRequestT_ok
#print axioms pbAuthEnableRequestT_ok
#print axioms pbAuthUserGrantRoleRequestT_ok
#print axioms pbAuthRoleAddRequestT_ok
#print axioms pbAuthRoleGrantPermissionRequestT_ok
#print axioms pbAuthUserAddRequestT_ok
#print axioms pbRangeRequestT_ok
#print axioms pbAuthenticateRequestT_ok
#print axioms pbLeaseTimeToLiveRequestT_ok
#print axioms pbLeaseLeasesRequestT_ok
#print axioms v3rpc.pbRangeRequestST_ok
#print axioms pbLeaseKeepAliveRequestT_ok
#print axioms v3rpc.pbWatchRequestT_ok
#print axioms etcd_dist.pbDefragmentRequestT_ok
#print axioms etcd_dist.pbHashKVRequestT_ok
#print axioms etcd_dist.pbAlarmRequestT_ok
#print axioms etcd_dist.pbMoveLeaderRequestT_ok
#print axioms etcd_dist.pbStatusRequestT_ok
#print axioms pbAuthDisableRequestT_ok
#print axioms pbAuthUserDeleteRequestT_ok
#print axioms pbAuthUserChangePasswordRequestT_ok
#print axioms pbAuthUserRevokeRoleRequestT_ok
#print axioms pbAuthRoleRevokePermissionRequestT_ok
#print axioms pbAuthRoleDeleteRequestT_ok
#print axioms pbAuthUserGetRequestT_ok
#print axioms pbAuthUserListRequestT_ok
#print axioms pbAuthRoleGetRequestT_ok
#print axioms pbAuthRoleListRequestT_ok
#print axioms pbAuthStatusRequestT_ok

end EtcdGrove
end Perennial

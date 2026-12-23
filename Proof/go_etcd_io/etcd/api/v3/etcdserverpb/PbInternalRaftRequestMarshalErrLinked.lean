/-
**`PbMarshalErrOk` at `etcdserverpb.InternalRaftRequest`, closed** (#91, landing B, 2026-12-23): `pbIrrC_marshalErrOk`
(`PbInternalRaftRequestMarshalErr.lean`) applied to the proofs of the failing `PbModelAppend` of `InternalRaftRequest` and of the
messages with strings it reaches. A linking module.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestMarshalErr
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelAppendErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelAppendErr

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem InternalRaftRequest.wp_PbModelAppendErr : InternalRaftRequest.PbModelAppend.specErr (GF := GF) (hG := hG) :=
  InternalRaftRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendVarint.wp
      RangeRequest.wp_PbModelSize
      PutRequest.wp_PbModelSize
      DeleteRangeRequest.wp_PbModelSize
      TxnRequest.wp_PbModelSize
      CompactionRequest.wp_PbModelSize
      LeaseGrantRequest.wp_PbModelSize
      LeaseRevokeRequest.wp_PbModelSize
      AlarmRequest.wp_PbModelSize
      LeaseCheckpointRequest.wp_PbModelSize
      LeasePrimaryRequest.wp_PbModelSize
      RequestHeader.wp_PbModelSize
      AuthEnableRequest.wp_PbModelSize
      AuthDisableRequest.wp_PbModelSize
      InternalAuthenticateRequest.wp_PbModelSize
      AuthStatusRequest.wp_PbModelSize
      AuthUserAddRequest.wp_PbModelSize
      AuthUserDeleteRequest.wp_PbModelSize
      AuthUserGetRequest.wp_PbModelSize
      AuthUserChangePasswordRequest.wp_PbModelSize
      AuthUserGrantRoleRequest.wp_PbModelSize
      AuthUserRevokeRoleRequest.wp_PbModelSize
      AuthUserListRequest.wp_PbModelSize
      AuthRoleListRequest.wp_PbModelSize
      AuthRoleAddRequest.wp_PbModelSize
      AuthRoleDeleteRequest.wp_PbModelSize
      AuthRoleGetRequest.wp_PbModelSize
      AuthRoleGrantPermissionRequest.wp_PbModelSize
      AuthRoleRevokePermissionRequest.wp_PbModelSize
      ClusterVersionSetRequest.wp_PbModelSize
      ClusterMemberAttrSetRequest.wp_PbModelSize
      DowngradeInfoSetRequest.wp_PbModelSize
      DowngradeVersionTestRequest.wp_PbModelSize
      RangeRequest.wp_PbModelAppend
      PutRequest.wp_PbModelAppend
      DeleteRangeRequest.wp_PbModelAppend
      TxnRequest.wp_PbModelAppend
      CompactionRequest.wp_PbModelAppend
      LeaseGrantRequest.wp_PbModelAppend
      LeaseRevokeRequest.wp_PbModelAppend
      AlarmRequest.wp_PbModelAppend
      LeaseCheckpointRequest.wp_PbModelAppend
      LeasePrimaryRequest.wp_PbModelAppend
      RequestHeader.wp_PbModelAppend
      AuthEnableRequest.wp_PbModelAppend
      AuthDisableRequest.wp_PbModelAppend
      InternalAuthenticateRequest.wp_PbModelAppend
      AuthStatusRequest.wp_PbModelAppend
      AuthUserAddRequest.wp_PbModelAppend
      AuthUserDeleteRequest.wp_PbModelAppend
      AuthUserGetRequest.wp_PbModelAppend
      AuthUserChangePasswordRequest.wp_PbModelAppend
      AuthUserGrantRoleRequest.wp_PbModelAppend
      AuthUserRevokeRoleRequest.wp_PbModelAppend
      AuthUserListRequest.wp_PbModelAppend
      AuthRoleListRequest.wp_PbModelAppend
      AuthRoleAddRequest.wp_PbModelAppend
      AuthRoleDeleteRequest.wp_PbModelAppend
      AuthRoleGetRequest.wp_PbModelAppend
      AuthRoleGrantPermissionRequest.wp_PbModelAppend
      AuthRoleRevokePermissionRequest.wp_PbModelAppend
      ClusterVersionSetRequest.wp_PbModelAppend
      ClusterMemberAttrSetRequest.wp_PbModelAppend
      DowngradeInfoSetRequest.wp_PbModelAppend
      DowngradeVersionTestRequest.wp_PbModelAppend
      (RequestHeader.PbModelAppend.wp_proofErr AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp)
      (InternalAuthenticateRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthUserAddRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp UserAddOptions.wp_PbModelSize UserAddOptions.wp_PbModelAppend)
      (AuthUserDeleteRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthUserGetRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthUserChangePasswordRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthUserGrantRoleRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthUserRevokeRoleRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthRoleAddRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthRoleDeleteRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthRoleGetRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthRoleGrantPermissionRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (AuthRoleRevokePermissionRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (ClusterVersionSetRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)
      (ClusterMemberAttrSetRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendVarint.wp Attributes.wp_PbModelSize (Attributes.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp))
      (DowngradeInfoSetRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendVarint.wp EncodeBool.wp AppendString.wp ValidString.wp)
      (DowngradeVersionTestRequest.PbModelAppend.wp_proofErr AppendTag.wp AppendString.wp ValidString.wp)

/-- See the file header. -/
theorem pbIrrC_marshalErrOk_linked : PbMarshalErrOk (pbIrrC (GF := GF)) irrRefused :=
  pbIrrC_marshalErrOk InternalRaftRequest.wp_PbModelSize InternalRaftRequest.wp_PbModelAppendErr

end linked

#print axioms pbIrrC_marshalErrOk_linked

end EtcdGrove
end Perennial

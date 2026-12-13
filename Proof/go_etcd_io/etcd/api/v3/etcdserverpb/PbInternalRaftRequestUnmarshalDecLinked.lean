/-
**`InternalRaftRequest.PbModelUnmarshal.specDec`, linked** (#37 IRR step 2a-ii, 2026-12-05): `wp_proofDec` (the decoded
message before its final freeze) applied to the linked proofs of the decoder's methods, as `wp_PbModelUnmarshal` in
`PbInternalRaftRequestCodecOkLinked.lean` (the same term, `wp_proof` replaced by `wp_proofDec`). Stated at
`HasLC.hasLC`, as the sub-message types' linked decoders are. A linking module: `proto.UnmarshalIRR`'s callee in the
apply package's and the server's `Link.lean`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestCodecOkLinked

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
theorem InternalRaftRequest.wp_PbModelUnmarshalDec :
    InternalRaftRequest.PbModelUnmarshal.specDec (GF := GF) (hG := hG) :=
  InternalRaftRequest.PbModelUnmarshal.wp_proofDec
    (InternalRaftRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (InternalRaftRequest.PbModelDecodeField.wp_proof ConsumeVarint.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
      RangeRequest.wp_PbModelDecode
      PutRequest.wp_PbModelDecode
      DeleteRangeRequest.wp_PbModelDecode
      TxnRequest.wp_PbModelDecode
      CompactionRequest.wp_PbModelDecode
      LeaseGrantRequest.wp_PbModelDecode
      LeaseRevokeRequest.wp_PbModelDecode
      AlarmRequest.wp_PbModelDecode
      (LeaseCheckpointRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp (LeaseCheckpointRequest.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp LeaseCheckpoint.wp_PbModelDecode))
      LeasePrimaryRequest.wp_PbModelDecode
      RequestHeader.wp_PbModelDecode
      AuthEnableRequest.wp_PbModelDecode
      AuthDisableRequest.wp_PbModelDecode
      InternalAuthenticateRequest.wp_PbModelDecode
      AuthStatusRequest.wp_PbModelDecode
      (AuthUserAddRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp (AuthUserAddRequest.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp UserAddOptions.wp_PbModelDecode ValidUTF8.wp))
      AuthUserDeleteRequest.wp_PbModelDecode
      AuthUserGetRequest.wp_PbModelDecode
      AuthUserChangePasswordRequest.wp_PbModelDecode
      AuthUserGrantRoleRequest.wp_PbModelDecode
      AuthUserRevokeRoleRequest.wp_PbModelDecode
      AuthUserListRequest.wp_PbModelDecode
      AuthRoleListRequest.wp_PbModelDecode
      AuthRoleAddRequest.wp_PbModelDecode
      AuthRoleDeleteRequest.wp_PbModelDecode
      AuthRoleGetRequest.wp_PbModelDecode
      (AuthRoleGrantPermissionRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp (AuthRoleGrantPermissionRequest.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp Permission.wp_PbModelDecode ValidUTF8.wp))
      AuthRoleRevokePermissionRequest.wp_PbModelDecode
      ClusterVersionSetRequest.wp_PbModelDecode
      (ClusterMemberAttrSetRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp (ClusterMemberAttrSetRequest.PbModelDecodeField.wp_proof ConsumeVarint.wp ConsumeBytes.wp SkipField.wp AppendTag.wp Attributes.wp_PbModelDecode))
      DowngradeInfoSetRequest.wp_PbModelDecode
      DowngradeVersionTestRequest.wp_PbModelDecode))

end linked

-- the axioms of the link: Lean's only
#print axioms InternalRaftRequest.wp_PbModelUnmarshalDec

end EtcdGrove
end Perennial

/-
**`apply.warnLend.law`, discharged** (#81, F1's fix, the Warn commit): the size triples `dispatch`'s deferred
warnings need of its replies (`WarnLend.lean`), from their proofs over the model: `proto.SizePb.wp_proof`, the
seven `PbModelSize.specHdrLent` closed in `ReplyLentLinked.lean`, and the seventeen reply types' `PbCodecOk`.
None rests on an axiom of this repository. A linking module (`dispatch`'s three proofs take the law; their
linking modules pass this).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLend
public import Proof.google_golang_org.protobuf.proto.SizePb
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplyLentLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponseCodecOkLinked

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem apply.warnLend_law_holds : apply.warnLend.law (GF := GF) (hG := hG) :=
  ⟨proto.SizePb.wp_proof, PutResponse.wp_PbModelSizeHdrLent, DeleteRangeResponse.wp_PbModelSizeHdrLent,
    RangeResponse.wp_PbModelSizeHdrLent, TxnResponse.wp_PbModelSizeHdrLent,
    CompactionResponse.wp_PbModelSizeHdrLent, LeaseGrantResponse.wp_PbModelSizeHdrLent,
    LeaseRevokeResponse.wp_PbModelSizeHdrLent,
    pbAuthEnableRespC_codecOk_linked, pbAuthDisableRespC_codecOk_linked, pbAuthStatusRespC_codecOk_linked,
    pbAuthUserAddRespC_codecOk_linked, pbAuthUserDeleteRespC_codecOk_linked,
    pbAuthUserChangePasswordRespC_codecOk_linked, pbAuthUserGrantRoleRespC_codecOk_linked,
    pbAuthUserRevokeRoleRespC_codecOk_linked, pbAuthRoleAddRespC_codecOk_linked,
    pbAuthRoleGrantPermissionRespC_codecOk_linked, pbAuthRoleRevokePermissionRespC_codecOk_linked,
    pbAuthRoleDeleteRespC_codecOk_linked, pbAuthenticateRespC_codecOk_linked,
    AlarmResponse.wp_PbModelSizeOwned, pbAuthUserGetRespC_codecOk_linked, pbAuthUserListRespC_codecOk_linked,
    pbAuthRoleGetRespC_codecOk_linked, pbAuthRoleListRespC_codecOk_linked⟩

end linked

#print axioms apply.warnLend_law_holds

end EtcdGrove
end Perennial

/-
**The Auth service's request models and `Authenticate`'s reply model, restated over their instances, are
protobuf's codec** (#81 K-a2, step S6, 2026-12-04): the bridges of `AuthMsgCodec.lean` with the instances'
linked contracts (`etcdserverpb/PbAuth*CodecOkLinked.lean`, `PbAuthenticate*CodecOkLinked.lean`), closed but
for the frozen requests' freeze laws (#37's, to come; `Authenticate`'s reply takes #37's landed law,
`etcdserverpb/PbOwnFreeze.lean`). A linking module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.client.v3.AuthGrantPermCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthUserAddCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeTxn
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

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
variable [pb_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem pbAuthEnableRequestU_codecOkE :
    (pbAuthEnableRequestU (GF := GF)).CodecOkE authEnableReqEncU :=
  ProtoMsg.codecOkE_of pbAuthEnableReqC_codecOk_linked pbAuthEnableReqC_ownedOk_linked
    (pbAuthEnableRequestU_codecAt (fun l c => authEnableReqOwnC_freeze l c ⊤))

theorem pbAuthUserGrantRoleRequestU_codecOkE :
    (pbAuthUserGrantRoleRequestU (GF := GF)).CodecOkE authUserGrantRoleReqEncU :=
  ProtoMsg.codecOkE_of pbAuthUserGrantRoleReqC_codecOk_linked pbAuthUserGrantRoleReqC_ownedOk_linked
    (pbAuthUserGrantRoleRequestU_codecAt (fun l c => authUserGrantRoleReqOwnC_freeze l c ⊤))

theorem pbAuthRoleAddRequestU_codecOkE :
    (pbAuthRoleAddRequestU (GF := GF)).CodecOkE authRoleAddReqEncU :=
  ProtoMsg.codecOkE_of pbAuthRoleAddReqC_codecOk_linked pbAuthRoleAddReqC_ownedOk_linked
    (pbAuthRoleAddRequestU_codecAt (fun l c => authRoleAddReqOwnC_freeze l c ⊤))

theorem pbAuthenticateRequestU_codecOkE :
    (pbAuthenticateRequestU (GF := GF)).CodecOkE authenticateReqEncU :=
  ProtoMsg.codecOkE_of pbAuthenticateReqC_codecOk_linked pbAuthenticateReqC_ownedOk_linked
    pbAuthenticateRequestU_codecAt

theorem pbAuthenticateResponseU_codecOkE :
    (pbAuthenticateResponseU (GF := GF)).CodecOkE authenticateRespEncU :=
  ProtoMsg.codecOkE_of pbAuthenticateRespC_codecOk_linked pbAuthenticateRespC_ownedOk_linked
    (pbAuthenticateResponseU_codecAt (fun l c => authenticateRespOwnC_freeze l c ⊤))

theorem pbAuthRoleGrantPermissionRequestU_codecOkE :
    (pbAuthRoleGrantPermissionRequestU (GF := GF)).CodecOkE authRoleGrantPermissionReqEncU :=
  ProtoMsg.codecOkE_of pbAuthRoleGrantPermissionReqC_codecOk_linked pbAuthRoleGrantPermissionReqC_ownedOk_linked
    (pbAuthRoleGrantPermissionRequestU_codecAt (fun l c => authRoleGrantPermissionReqOwnC_freeze l c ⊤))

theorem pbAuthUserAddRequestU_codecOkE :
    (pbAuthUserAddRequestU (GF := GF)).CodecOkE authUserAddReqEncU :=
  ProtoMsg.codecOkE_of pbAuthUserAddReqC_codecOk_linked pbAuthUserAddReqC_ownedOk_linked
    pbAuthUserAddRequestU_codecAt

end linked

-- the axioms of the check: Lean's only
#print axioms pbAuthEnableRequestU_codecOkE
#print axioms pbAuthUserGrantRoleRequestU_codecOkE
#print axioms pbAuthRoleAddRequestU_codecOkE
#print axioms pbAuthenticateRequestU_codecOkE
#print axioms pbAuthenticateResponseU_codecOkE
#print axioms pbAuthRoleGrantPermissionRequestU_codecOkE
#print axioms pbAuthUserAddRequestU_codecOkE

end EtcdGrove
end Perennial

/-
**The Auth service's five replies, restated over their instances, are protobuf's codec, closed** (#81 K-a2,
S6 preparation, 2026-12-04): `pbXResponseU_codecAt` (`AuthRespCodec.lean`) with the instances' linked
contracts (`PbAuth*ResponseCodecOkLinked.lean`). No hypothesis (the replies' `recv` is `True`). A linking
module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.AuthRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponseCodecOkLinked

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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]
variable [package_sem'' : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`pbAuthUserAddResponse`, restated, is protobuf's codec** (closed). -/
theorem pbAuthUserAddResponseU_codecOkE :
    (pbAuthUserAddResponseU (GF := GF)).CodecOkE authUserAddRepEnc :=
  ProtoMsg.codecOkE_of pbAuthUserAddRespC_codecOk_linked pbAuthUserAddRespC_ownedOk_linked (pbAuthUserAddResponseU_codecAt)

/-- **`pbAuthUserGrantRoleResponse`, restated, is protobuf's codec** (closed). -/
theorem pbAuthUserGrantRoleResponseU_codecOkE :
    (pbAuthUserGrantRoleResponseU (GF := GF)).CodecOkE authUserGrantRoleRepEnc :=
  ProtoMsg.codecOkE_of pbAuthUserGrantRoleRespC_codecOk_linked pbAuthUserGrantRoleRespC_ownedOk_linked (pbAuthUserGrantRoleResponseU_codecAt)

/-- **`pbAuthRoleAddResponse`, restated, is protobuf's codec** (closed). -/
theorem pbAuthRoleAddResponseU_codecOkE :
    (pbAuthRoleAddResponseU (GF := GF)).CodecOkE authRoleAddRepEnc :=
  ProtoMsg.codecOkE_of pbAuthRoleAddRespC_codecOk_linked pbAuthRoleAddRespC_ownedOk_linked (pbAuthRoleAddResponseU_codecAt)

/-- **`pbAuthRoleGrantPermissionResponse`, restated, is protobuf's codec** (closed). -/
theorem pbAuthRoleGrantPermissionResponseU_codecOkE :
    (pbAuthRoleGrantPermissionResponseU (GF := GF)).CodecOkE authRoleGrantPermissionRepEnc :=
  ProtoMsg.codecOkE_of pbAuthRoleGrantPermissionRespC_codecOk_linked pbAuthRoleGrantPermissionRespC_ownedOk_linked (pbAuthRoleGrantPermissionResponseU_codecAt)

/-- **`pbAuthEnableResponse`, restated, is protobuf's codec** (closed). -/
theorem pbAuthEnableResponseU_codecOkE :
    (pbAuthEnableResponseU (GF := GF)).CodecOkE authEnableRepEnc :=
  ProtoMsg.codecOkE_of pbAuthEnableRespC_codecOk_linked pbAuthEnableRespC_ownedOk_linked (pbAuthEnableResponseU_codecAt)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserAddResponseU_codecOkE
#print axioms pbAuthUserGrantRoleResponseU_codecOkE
#print axioms pbAuthRoleAddResponseU_codecOkE
#print axioms pbAuthRoleGrantPermissionResponseU_codecOkE
#print axioms pbAuthEnableResponseU_codecOkE

end EtcdGrove
end Perennial

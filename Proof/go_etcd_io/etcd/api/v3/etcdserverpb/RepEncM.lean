/-
**The encodings of seventeen replies whose model is the wire content** (K-a2, 2026-12-28; heap-free): Maintenance's
(Defragment, HashKV, Alarm, MoveLeader, Status, Downgrade) and Auth's admin and query replies. A model's `enc` names them: a content that
marshals (its strings valid UTF-8, its unknown fields well-formed), encoded as Go's generated marshal encodes it
(`Pb…Response.lean`). A reply is bounded by its server's `grpcRepliesFit`, not here.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcBase
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open EtcdPb

/-- **The encodings of a `DefragmentResponse`.** -/
def defragRepEncM : DefragRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => defragRespUfValid c) defragRespEnc

/-- **The encodings of a `HashKVResponse`.** -/
def hashKVRepEncM : HashKVRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => hashKVRespUfValid c) hashKVRespEnc

/-- **The encodings of a `AlarmResponse`.** -/
def alarmRepEncM : AlarmRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => alarmRespUfValid c) alarmRespEnc

/-- **The encodings of a `DowngradeResponse`**: no unknown fields, as a server's reply has none. -/
def downgradeRepEncM : DowngradeRespC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => models_lab.pbcodec.utf8Valid c.version = true ∧ downgradeRespUfValid c ∧ c.uf = []) downgradeRespEnc

/-- **The encodings of a `MoveLeaderResponse`.** -/
def moveLeaderRepEncM : MoveLeaderRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => moveLeaderRespUfValid c) moveLeaderRespEnc

/-- **The encodings of a `AuthDisableResponse`.** -/
def authDisableRepEncM : AuthDisableRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authDisableRespUfValid c) authDisableRespEnc

/-- **The encodings of a `AuthUserDeleteResponse`.** -/
def authUserDeleteRepEncM : AuthUserDeleteRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authUserDeleteRespUfValid c) authUserDeleteRespEnc

/-- **The encodings of a `AuthUserChangePasswordResponse`.** -/
def authUserChangePasswordRepEncM : AuthUserChangePasswordRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authUserChangePasswordRespUfValid c) authUserChangePasswordRespEnc

/-- **The encodings of a `AuthUserRevokeRoleResponse`.** -/
def authUserRevokeRoleRepEncM : AuthUserRevokeRoleRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authUserRevokeRoleRespUfValid c) authUserRevokeRoleRespEnc

/-- **The encodings of a `AuthRoleRevokePermissionResponse`.** -/
def authRoleRevokePermissionRepEncM : AuthRoleRevokePermissionRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authRoleRevokePermissionRespUfValid c) authRoleRevokePermissionRespEnc

/-- **The encodings of a `AuthRoleDeleteResponse`.** -/
def authRoleDeleteRepEncM : AuthRoleDeleteRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authRoleDeleteRespUfValid c) authRoleDeleteRespEnc

/-- **The encodings of a `AuthUserGetResponse`.** -/
def authUserGetRepEncM : AuthUserGetRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => (∀ s ∈ c.roles, models_lab.pbcodec.utf8Valid s = true) ∧ authUserGetRespUfValid c) authUserGetRespEnc

/-- **The encodings of a `AuthUserListResponse`.** -/
def authUserListRepEncM : AuthUserListRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => (∀ s ∈ c.users, models_lab.pbcodec.utf8Valid s = true) ∧ authUserListRespUfValid c) authUserListRespEnc

/-- **The encodings of a `AuthRoleGetResponse`.** -/
def authRoleGetRepEncM : AuthRoleGetRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authRoleGetRespUfValid c) authRoleGetRespEnc

/-- **The encodings of a `AuthRoleListResponse`.** -/
def authRoleListRepEncM : AuthRoleListRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => (∀ s ∈ c.roles, models_lab.pbcodec.utf8Valid s = true) ∧ authRoleListRespUfValid c) authRoleListRespEnc

/-- **The encodings of a `AuthStatusResponse`.** -/
def authStatusRepEncM : AuthStatusRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => authStatusRespUfValid c) authStatusRespEnc

/-- **The encodings of a `StatusResponse`.** -/
def statusRepEncM : StatusRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => statusRespStrValid c ∧ statusRespUfValid c) statusRespEnc

end EtcdGrove
end Perennial

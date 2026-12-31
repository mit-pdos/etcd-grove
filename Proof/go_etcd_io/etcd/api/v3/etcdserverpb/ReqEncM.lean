/-
**The encodings of seventeen requests whose model is the wire content** (K-a2, 2026-12-28; heap-free): Maintenance's
(Defragment, HashKV, Alarm, MoveLeader, Status, Downgrade) and Auth's admin and query requests. A model's `enc` and its wire part name
them: a content that marshals, with no unknown fields, below grpc's message limit, encoded as Go's generated marshal
encodes it (`Pb…Request.lean`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcBase
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open EtcdPb

/-- **The encodings of a `DefragmentRequest`.** -/
def defragReqEncM : DefragReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire defragReqSchema c.uf ∧ c.uf = [] ∧ defragReqSize c < grpcMsgMax)
    defragReqEnc

/-- **The encodings of a `HashKVRequest`.** -/
def hashKVReqEncM : HashKVReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire hashKVReqSchema c.uf ∧ c.uf = [] ∧ hashKVReqSize c < grpcMsgMax)
    hashKVReqEnc

/-- **The encodings of a `AlarmRequest`.** -/
def alarmReqEncM : AlarmReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire alarmReqSchema c.uf ∧ c.uf = [] ∧ alarmReqSize c < grpcMsgMax)
    alarmReqEnc

/-- **The encodings of a `MoveLeaderRequest`.** -/
def moveLeaderReqEncM : MoveLeaderReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire moveLeaderReqSchema c.uf ∧ c.uf = [] ∧ moveLeaderReqSize c < grpcMsgMax)
    moveLeaderReqEnc

/-- **The encodings of a `StatusRequest`.** -/
def statusReqEncM : StatusReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire statusReqSchema c.uf ∧ c.uf = [] ∧ statusReqSize c < grpcMsgMax)
    statusReqEnc

/-- **The encodings of a `AuthDisableRequest`.** -/
def authDisableReqEncM : AuthDisableReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire authDisableReqSchema c.uf ∧ c.uf = [] ∧ authDisableReqSize c < grpcMsgMax)
    authDisableReqEnc

/-- **The encodings of a `DowngradeRequest`.** -/
def downgradeReqEncM : DowngradeReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => downgradeReqStrOk c ∧ ufWire downgradeReqSchema c.uf ∧ c.uf = [] ∧ downgradeReqSize c < grpcMsgMax)
    downgradeReqEnc

/-- **The encodings of a `AuthUserDeleteRequest`.** -/
def authUserDeleteReqEncM : AuthUserDeleteReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => models_lab.pbcodec.utf8Valid c.name = true ∧ ufWire authUserDeleteReqSchema c.uf ∧ c.uf = [] ∧ authUserDeleteReqSize c < grpcMsgMax)
    authUserDeleteReqEnc

/-- **The encodings of a `AuthUserChangePasswordRequest`.** -/
def authUserChangePasswordReqEncM : AuthUserChangePasswordReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => authUserChangePasswordReqStrOk c ∧ ufWire authUserChangePasswordReqSchema c.uf ∧ c.uf = [] ∧ authUserChangePasswordReqSize c < grpcMsgMax)
    authUserChangePasswordReqEnc

/-- **The encodings of a `AuthUserRevokeRoleRequest`.** -/
def authUserRevokeRoleReqEncM : AuthUserRevokeRoleReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => authUserRevokeRoleReqStrOk c ∧ ufWire authUserRevokeRoleReqSchema c.uf ∧ c.uf = [] ∧ authUserRevokeRoleReqSize c < grpcMsgMax)
    authUserRevokeRoleReqEnc

/-- **The encodings of a `AuthRoleRevokePermissionRequest`.** -/
def authRoleRevokePermissionReqEncM : AuthRoleRevokePermissionReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => models_lab.pbcodec.utf8Valid c.role = true ∧ ufWire authRoleRevokePermissionReqSchema c.uf ∧ c.uf = [] ∧ authRoleRevokePermissionReqSize c < grpcMsgMax)
    authRoleRevokePermissionReqEnc

/-- **The encodings of a `AuthRoleDeleteRequest`.** -/
def authRoleDeleteReqEncM : AuthRoleDeleteReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => models_lab.pbcodec.utf8Valid c.role = true ∧ ufWire authRoleDeleteReqSchema c.uf ∧ c.uf = [] ∧ authRoleDeleteReqSize c < grpcMsgMax)
    authRoleDeleteReqEnc

/-- **The encodings of a `AuthUserGetRequest`.** -/
def authUserGetReqEncM : AuthUserGetReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => models_lab.pbcodec.utf8Valid c.name = true ∧ ufWire authUserGetReqSchema c.uf ∧ c.uf = [] ∧ authUserGetReqSize c < grpcMsgMax)
    authUserGetReqEnc

/-- **The encodings of a `AuthUserListRequest`.** -/
def authUserListReqEncM : AuthUserListReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire authUserListReqSchema c.uf ∧ c.uf = [] ∧ authUserListReqSize c < grpcMsgMax)
    authUserListReqEnc

/-- **The encodings of a `AuthRoleGetRequest`.** -/
def authRoleGetReqEncM : AuthRoleGetReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => models_lab.pbcodec.utf8Valid c.role = true ∧ ufWire authRoleGetReqSchema c.uf ∧ c.uf = [] ∧ authRoleGetReqSize c < grpcMsgMax)
    authRoleGetReqEnc

/-- **The encodings of a `AuthRoleListRequest`.** -/
def authRoleListReqEncM : AuthRoleListReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire authRoleListReqSchema c.uf ∧ c.uf = [] ∧ authRoleListReqSize c < grpcMsgMax)
    authRoleListReqEnc

/-- **The encodings of a `AuthStatusRequest`.** -/
def authStatusReqEncM : AuthStatusReqC → List w8 → Prop :=
  wireEncRel (fun c => c)
    (fun c => ufWire authStatusReqSchema c.uf ∧ c.uf = [] ∧ authStatusReqSize c < grpcMsgMax)
    authStatusReqEnc

end EtcdGrove
end Perennial

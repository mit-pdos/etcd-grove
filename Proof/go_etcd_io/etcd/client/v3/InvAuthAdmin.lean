/-
**The Auth service's administration messages beyond `SetUp`'s** (#101 item 6, 2026-12-21, the `authAdmin`
workload): the `ProtoMsg` models of the requests and replies of `AuthDisable`, `UserDelete`,
`UserChangePassword`, `UserRevokeRole`, `RoleRevokePermission` and `RoleDelete`, in Maintenance's style
(`examples/etcd/dist/MaintMsg.lean`; coordinator-E's condition on the registrations, #101 7906375531): the
model, the stored form, the size and the frozen view are the descriptor-backed protobuf instances'
(`etcdserverpb/PbAuth*{Request,Response}.lean`, namespace `EtcdPb`); only the ownership wrappers are written here.
The models are registered once each (`PerTypeAuthAdmin.lean`).

- A request's model is its wire content (`AuthUserDeleteReqC`, ...). `send`: the sender's owned struct, the
  model its fields with no unknown fields, the struct's unknown fields `nil` (every request is a literal of
  `clientv3`'s `auth.go`); `RoleRevokePermission`'s `Key` and `RangeEnd` read-only slices holding the model's
  bytes. `wireLen`: the instance's size. `recv`: the instance's frozen view (`...ReqRoC`), and that size below
  `grpcMsgMax`, the bound every sender proves for `Invoke` (landing B1 of #91).
- `UserChangePassword`'s decoded request is the handler's own (`EtcdServer.UserChangePassword` replaces the
  password by its hash; as `pbAuthenticateRequestU`): `recv` only `⌜l ≠ null⌝`, `recvOwn` the instance's
  owned `authUserChangePasswordReqOwnC`, its size below `grpcMsgMax`.
- A reply's model is its wire content (`AuthUserDeleteRespC`, ...), sent frozen (`...RespRoC`); the client
  reads nothing of it but that it is not `nil` (as `pbDefragmentResponse`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.api.v3

/-! ## The models are countable (a call's queues hold them) -/

/-- A response header's content is countable (as `etcd_dist.HdrC.msgCountable`; local to this file). -/
@[instance_reducible] def authAdminHdrCnt : Pos.Countable HdrC :=
  .ofInjective (fun r => Pos.Countable.encode (r.clusterId, r.memberId, r.revision, r.raftTerm, r.leaderId, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

attribute [local instance] authAdminHdrCnt

instance AuthDisableReqC.msgCountable : Pos.Countable AuthDisableReqC :=
  .ofInjective (fun r => Pos.Countable.encode r.uf)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthDisableRespC.msgCountable : Pos.Countable AuthDisableRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserDeleteReqC.msgCountable : Pos.Countable AuthUserDeleteReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.name, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserDeleteRespC.msgCountable : Pos.Countable AuthUserDeleteRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserChangePasswordReqC.msgCountable : Pos.Countable AuthUserChangePasswordReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.name, r.password, r.hashedPassword, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserChangePasswordRespC.msgCountable : Pos.Countable AuthUserChangePasswordRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserRevokeRoleReqC.msgCountable : Pos.Countable AuthUserRevokeRoleReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.name, r.role, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserRevokeRoleRespC.msgCountable : Pos.Countable AuthUserRevokeRoleRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleRevokePermissionReqC.msgCountable : Pos.Countable AuthRoleRevokePermissionReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.role, r.key, r.rangeEnd, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleRevokePermissionRespC.msgCountable : Pos.Countable AuthRoleRevokePermissionRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleDeleteReqC.msgCountable : Pos.Countable AuthRoleDeleteReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.role, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleDeleteRespC.msgCountable : Pos.Countable AuthRoleDeleteRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*pb.AuthDisableRequest`** on the wire (see the file header). -/
def pbAuthDisableRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthDisableRequest.ty
  M := AuthDisableReqC
  tree := authDisableReqTree
  send p m := iprop(∃ v : etcdserverpb.AuthDisableRequest, p ↦ v ∗
    ⌜m = ⟨[]⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := authDisableReqSize
  recv p m := iprop(authDisableReqRoC p m ∗ ⌜authDisableReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthDisableRequest))
  own p := iprop(∃ v : etcdserverpb.AuthDisableRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserDeleteRequest`** on the wire (see the file header). -/
def pbAuthUserDeleteRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserDeleteRequest.ty
  M := AuthUserDeleteReqC
  tree := authUserDeleteReqTree
  send p m := iprop(∃ v : etcdserverpb.AuthUserDeleteRequest, p ↦ v ∗
    ⌜m = ⟨v.Name', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := authUserDeleteReqSize
  recv p m := iprop(authUserDeleteReqRoC p m ∗ ⌜authUserDeleteReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserDeleteRequest))
  own p := iprop(∃ v : etcdserverpb.AuthUserDeleteRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserChangePasswordRequest`** on the wire (see the file header). -/
def pbAuthUserChangePasswordRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserChangePasswordRequest.ty
  M := AuthUserChangePasswordReqC
  tree := authUserChangePasswordReqTree
  send p m := iprop(∃ v : etcdserverpb.AuthUserChangePasswordRequest, p ↦ v ∗
    ⌜m = ⟨v.Name', v.Password', v.HashedPassword', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := authUserChangePasswordReqSize
  recv p _ := iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  recvOwn p m := iprop(authUserChangePasswordReqOwnC p m ∗ ⌜authUserChangePasswordReqSize m < grpcMsgMax⌝)
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserChangePasswordRequest))
  own p := iprop(∃ v : etcdserverpb.AuthUserChangePasswordRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserRevokeRoleRequest`** on the wire (see the file header). -/
def pbAuthUserRevokeRoleRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserRevokeRoleRequest.ty
  M := AuthUserRevokeRoleReqC
  tree := authUserRevokeRoleReqTree
  send p m := iprop(∃ v : etcdserverpb.AuthUserRevokeRoleRequest, p ↦ v ∗
    ⌜m = ⟨v.Name', v.Role', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := authUserRevokeRoleReqSize
  recv p m := iprop(authUserRevokeRoleReqRoC p m ∗ ⌜authUserRevokeRoleReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserRevokeRoleRequest))
  own p := iprop(∃ v : etcdserverpb.AuthUserRevokeRoleRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleRevokePermissionRequest`** on the wire (see the file header). -/
def pbAuthRoleRevokePermissionRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleRevokePermissionRequest.ty
  M := AuthRoleRevokePermissionReqC
  tree := authRoleRevokePermissionReqTree
  send p m := iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionRequest, p ↦ v ∗
    ⌜m.role = v.Role' ∧ m.uf = [] ∧ v.unknownFields' = slice.nil⌝ ∗
    v.Key' ↦*□ m.key ∗ v.RangeEnd' ↦*□ m.rangeEnd)
  wireLen := authRoleRevokePermissionReqSize
  recv p m := iprop(authRoleRevokePermissionReqRoC p m ∗ ⌜authRoleRevokePermissionReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionRequest))
  own p := iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleDeleteRequest`** on the wire (see the file header). -/
def pbAuthRoleDeleteRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleDeleteRequest.ty
  M := AuthRoleDeleteReqC
  tree := authRoleDeleteReqTree
  send p m := iprop(∃ v : etcdserverpb.AuthRoleDeleteRequest, p ↦ v ∗
    ⌜m = ⟨v.Role', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := authRoleDeleteReqSize
  recv p m := iprop(authRoleDeleteReqRoC p m ∗ ⌜authRoleDeleteReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleDeleteRequest))
  own p := iprop(∃ v : etcdserverpb.AuthRoleDeleteRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-! ## Replies (as `pbDefragmentResponse`) -/

/-- **A `*pb.AuthDisableResponse`** on the wire: sent frozen; the client reads only that it is not `nil`. -/
def pbAuthDisableResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthDisableResponse.ty
  M := AuthDisableRespC
  tree := authDisableRespTree
  send := authDisableRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthDisableResponse))
  own p := iprop(∃ v : etcdserverpb.AuthDisableResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbAuthDisableResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthDisableResponse_notKv : ¬ kvRespTy (pbAuthDisableResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthDisableResponse, etcdserverpb.AuthDisableResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthUserDeleteResponse`** on the wire: sent frozen; the client reads only that it is not `nil`. -/
def pbAuthUserDeleteResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserDeleteResponse.ty
  M := AuthUserDeleteRespC
  tree := authUserDeleteRespTree
  send := authUserDeleteRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserDeleteResponse))
  own p := iprop(∃ v : etcdserverpb.AuthUserDeleteResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbAuthUserDeleteResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthUserDeleteResponse_notKv : ¬ kvRespTy (pbAuthUserDeleteResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthUserDeleteResponse, etcdserverpb.AuthUserDeleteResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthUserChangePasswordResponse`** on the wire: sent frozen; the client reads only that it is not `nil`. -/
def pbAuthUserChangePasswordResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserChangePasswordResponse.ty
  M := AuthUserChangePasswordRespC
  tree := authUserChangePasswordRespTree
  send := authUserChangePasswordRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse))
  own p := iprop(∃ v : etcdserverpb.AuthUserChangePasswordResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbAuthUserChangePasswordResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthUserChangePasswordResponse_notKv : ¬ kvRespTy (pbAuthUserChangePasswordResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthUserChangePasswordResponse, etcdserverpb.AuthUserChangePasswordResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthUserRevokeRoleResponse`** on the wire: sent frozen; the client reads only that it is not `nil`. -/
def pbAuthUserRevokeRoleResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserRevokeRoleResponse.ty
  M := AuthUserRevokeRoleRespC
  tree := authUserRevokeRoleRespTree
  send := authUserRevokeRoleRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserRevokeRoleResponse))
  own p := iprop(∃ v : etcdserverpb.AuthUserRevokeRoleResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbAuthUserRevokeRoleResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthUserRevokeRoleResponse_notKv : ¬ kvRespTy (pbAuthUserRevokeRoleResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthUserRevokeRoleResponse, etcdserverpb.AuthUserRevokeRoleResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthRoleRevokePermissionResponse`** on the wire: sent frozen; the client reads only that it is not `nil`. -/
def pbAuthRoleRevokePermissionResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleRevokePermissionResponse.ty
  M := AuthRoleRevokePermissionRespC
  tree := authRoleRevokePermissionRespTree
  send := authRoleRevokePermissionRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse))
  own p := iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbAuthRoleRevokePermissionResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthRoleRevokePermissionResponse_notKv : ¬ kvRespTy (pbAuthRoleRevokePermissionResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthRoleRevokePermissionResponse, etcdserverpb.AuthRoleRevokePermissionResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthRoleDeleteResponse`** on the wire: sent frozen; the client reads only that it is not `nil`. -/
def pbAuthRoleDeleteResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleDeleteResponse.ty
  M := AuthRoleDeleteRespC
  tree := authRoleDeleteRespTree
  send := authRoleDeleteRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleDeleteResponse))
  own p := iprop(∃ v : etcdserverpb.AuthRoleDeleteResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbAuthRoleDeleteResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthRoleDeleteResponse_notKv : ¬ kvRespTy (pbAuthRoleDeleteResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthRoleDeleteResponse, etcdserverpb.AuthRoleDeleteResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

end defs

end EtcdGrove
end Perennial

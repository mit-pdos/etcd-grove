/-
**The Auth service's administration messages beyond `SetUp`'s** (#101 item 6, 2026-12-21, the `authAdmin`
workload): the `ProtoMsg` models of the requests and replies of `AuthDisable`, `UserDelete`,
`UserChangePassword`, `UserRevokeRole`, `RoleRevokePermission` and `RoleDelete`, in the shape of
`InvAuthConn.lean`'s (`SetUp`'s five, E2h). Hand-written, as Maintenance's (`MaintMsg.lean`): the models are
trusted text, registered once each (`PerTypeAuthAdmin.lean`).

- A request's model is what its wire message carries: `AuthDisable` nothing; a user's or a role's name; a
  password change the user's name and the new password (`HashedPassword` empty, as `clientv3` sends it); a
  role revocation the user and the role; a permission revocation the role, the key and the range end.
- `send`: the sender's owned struct at the model's fields, its unknown fields `nil` (every request is a
  literal of `clientv3`'s `auth.go`; `RoleRevokePermission`'s `Key` and `RangeEnd` read-only slices).
- `recv`: the decoded copy, read-only, as the auth store's own request predicates (`auth/Requests.lean`:
  `userDeleteReqIs`, `userRevokeRoleReqIs`, `roleDeleteReqIs`, `roleRevokePermissionReqIs`), with its
  unknown fields read-only at some bytes; `UserChangePassword`'s name read-only and (`recvOwn`) its
  `Password` and `HashedPassword` the handler's own, as `UserAdd`'s: `EtcdServer.UserChangePassword`
  replaces the password by its hash.
- `wireLen`: the strings' lengths and `wireSlack` (no nested message).
- A reply's model is nothing (`Unit`): the workload reads no reply; the sender's is not `nil`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The stored forms -/

/-- **The store of an auth disable request**: nothing. -/
def authDisableReqTree (_ : Unit) : VTree :=
  .strct etcdserverpb.AuthDisableRequest.ty [] []

/-- **The store of a user deletion**: the user's name. -/
def userDeleteReqTree (m : GoString) : VTree :=
  .strct etcdserverpb.AuthUserDeleteRequest.ty [(go!"Name", go.string)] [.leaf #m]

/-- **The store of a password change**: the user's name and the new password (`HashedPassword`
empty, as the client sends it). -/
def userChangePasswordReqTree (m : GoString × GoString) : VTree :=
  .strct etcdserverpb.AuthUserChangePasswordRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string)] [.leaf #m.1, .leaf #m.2]

/-- **The store of a role revocation from a user**: the user and the role. -/
def userRevokeRoleReqTree (m : GoString × GoString) : VTree :=
  .strct etcdserverpb.AuthUserRevokeRoleRequest.ty
    [(go!"Name", go.string), (go!"Role", go.string)] [.leaf #m.1, .leaf #m.2]

/-- **The store of a permission revocation**: the role, the key and the range end (`nil` if empty). -/
def roleRevokePermissionReqTree (m : GoString × GoString × GoString) : VTree :=
  .strct etcdserverpb.AuthRoleRevokePermissionRequest.ty
    [(go!"Role", go.string), (go!"Key", go.GoType.SliceType go.byte),
     (go!"RangeEnd", go.GoType.SliceType go.byte)]
    [.leaf #m.1, bytesTree go.byte m.2.1, bytesTree go.byte m.2.2]

/-- **The store of a role deletion**: the role. -/
def roleDeleteReqTree (m : GoString) : VTree :=
  .strct etcdserverpb.AuthRoleDeleteRequest.ty [(go!"Role", go.string)] [.leaf #m]

/-! ## Requests -/

/-- **A `*pb.AuthDisableRequest`** on the wire: nothing (as `pbAuthEnableRequest`). -/
def pbAuthDisableRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthDisableRequest.ty
  M := Unit
  tree := authDisableReqTree
  send inp _ := iprop(∃ req : etcdserverpb.AuthDisableRequest, inp ↦ req ∗
    ⌜req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r _ := iprop(⌜r ≠ null⌝ ∗ ∃ (u : List w8) (us : GoSlice),
    r.[etcdserverpb.AuthDisableRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthDisableRequest))
  own l := iprop(∃ v : etcdserverpb.AuthDisableRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserDeleteRequest`** on the wire: the user's name. -/
def pbAuthUserDeleteRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserDeleteRequest.ty
  M := GoString
  tree := userDeleteReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthUserDeleteRequest, inp ↦ req ∗
    ⌜req.Name' = m ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.length + wireSlack
  recv r m := iprop(auth.userDeleteReqIs r m ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthUserDeleteRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteRequest))
  own l := iprop(∃ v : etcdserverpb.AuthUserDeleteRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserChangePasswordRequest`** on the wire: the user's name and the new password; the
decoded name read-only and its passwords the receiver's own (as `pbAuthUserAddRequest`'s). -/
def pbAuthUserChangePasswordRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserChangePasswordRequest.ty
  M := GoString × GoString
  tree := userChangePasswordReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthUserChangePasswordRequest, inp ↦ req ∗
    ⌜req.Name' = m.1 ∧ req.Password' = m.2 ∧ req.HashedPassword' = [] ∧
      req.unknownFields' = slice.nil⌝)
  wireLen m := m.1.length + m.2.length + wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Name" r ↦□ m.1 ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthUserChangePasswordRequest r u)
  recv_persistent _ _ := inferInstance
  recvOwn r m := iprop(
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Password" r ↦ m.2 ∗
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"HashedPassword" r ↦ ([] : GoString))
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordRequest))
  own l := iprop(∃ v : etcdserverpb.AuthUserChangePasswordRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserRevokeRoleRequest`** on the wire: the user and the role. -/
def pbAuthUserRevokeRoleRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserRevokeRoleRequest.ty
  M := GoString × GoString
  tree := userRevokeRoleReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthUserRevokeRoleRequest, inp ↦ req ∗
    ⌜req.Name' = m.1 ∧ req.Role' = m.2 ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.1.length + m.2.length + wireSlack
  recv r m := iprop(auth.userRevokeRoleReqIs r m.1 m.2 ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthUserRevokeRoleRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleRequest))
  own l := iprop(∃ v : etcdserverpb.AuthUserRevokeRoleRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleRevokePermissionRequest`** on the wire: the role, the key and the range end
(the sender's slices read-only; a key shorter than a slice's bound, as `RoleGrantPermission`'s). -/
def pbAuthRoleRevokePermissionRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleRevokePermissionRequest.ty
  M := GoString × GoString × GoString
  tree := roleRevokePermissionReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthRoleRevokePermissionRequest, inp ↦ req ∗
    ⌜req.Role' = m.1 ∧ req.unknownFields' = slice.nil ∧ m.2.1.length < 2 ^ 63 - 1 ∧
      m.2.2.length < 2 ^ 63 - 1⌝ ∗
    req.Key' ↦*□ m.2.1 ∗ req.RangeEnd' ↦*□ m.2.2)
  wireLen m := m.1.length + m.2.1.length + m.2.2.length + wireSlack
  recv r m := iprop(auth.roleRevokePermissionReqIs r m.1 m.2.1 m.2.2 ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthRoleRevokePermissionRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionRequest))
  own l := iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleDeleteRequest`** on the wire: the role. -/
def pbAuthRoleDeleteRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleDeleteRequest.ty
  M := GoString
  tree := roleDeleteReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthRoleDeleteRequest, inp ↦ req ∗
    ⌜req.Role' = m ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.length + wireSlack
  recv r m := iprop(auth.roleDeleteReqIs r m ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthRoleDeleteRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteRequest))
  own l := iprop(∃ v : etcdserverpb.AuthRoleDeleteRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-! ## Replies (nothing the client reads; the sender's is not `nil`, as `pbAuthUserAddResponse`) -/

def pbAuthDisableResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthDisableResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthDisableResponse.ty
  send l _ := iprop(⌜l ≠ null⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthDisableResponse))
  own l := iprop(∃ v : etcdserverpb.AuthDisableResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

def pbAuthUserDeleteResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserDeleteResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthUserDeleteResponse.ty
  send l _ := iprop(⌜l ≠ null⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteResponse))
  own l := iprop(∃ v : etcdserverpb.AuthUserDeleteResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

def pbAuthUserChangePasswordResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserChangePasswordResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthUserChangePasswordResponse.ty
  send l _ := iprop(⌜l ≠ null⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse))
  own l := iprop(∃ v : etcdserverpb.AuthUserChangePasswordResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

def pbAuthUserRevokeRoleResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserRevokeRoleResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthUserRevokeRoleResponse.ty
  send l _ := iprop(⌜l ≠ null⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleResponse))
  own l := iprop(∃ v : etcdserverpb.AuthUserRevokeRoleResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

def pbAuthRoleRevokePermissionResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleRevokePermissionResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthRoleRevokePermissionResponse.ty
  send l _ := iprop(⌜l ≠ null⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse))
  own l := iprop(∃ v : etcdserverpb.AuthRoleRevokePermissionResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

def pbAuthRoleDeleteResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleDeleteResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthRoleDeleteResponse.ty
  send l _ := iprop(⌜l ≠ null⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteResponse))
  own l := iprop(∃ v : etcdserverpb.AuthRoleDeleteResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

end defs

end EtcdGrove
end Perennial

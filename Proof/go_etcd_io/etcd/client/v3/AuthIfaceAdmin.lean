/-
**The interface of the Auth service's administration message models beyond `SetUp`'s on the client side**
(#101 item 6, 2026-12-21; as `AuthIface.lean` for `InvAuthAdmin.lean`'s models): what the client's calls
(`authClient__{AuthDisable,UserDelete,UserChangePassword,UserRevokeRole,RoleRevokePermission,RoleDelete}.lean`)
and the generated stubs (`etcdserverpb/authClient__*.lean`) use of them:

- **Producer laws** (`*_send_intro`): the client's request literal (`inp ↦ req`, its fields as the model
  reads them, no unknown fields; `RoleRevokePermission`'s `Key` and `RangeEnd` read-only slices) is the
  model's `send`.
- **Blank laws** (`*_blank_intro`): the stub's zero reply is the model's `blank`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## Producer laws -/

theorem pbAuthDisableRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthDisableRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢ |={⊤}=> (pbAuthDisableRequest (GF := GF)).send inp () := by
  simp only [pbAuthDisableRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

theorem pbAuthUserDeleteRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserDeleteRequest)
    (n : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserDeleteRequest (GF := GF)).send inp n := by
  simp only [pbAuthUserDeleteRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

theorem pbAuthUserChangePasswordRequest_send_intro (inp : Loc)
    (req : etcdserverpb.AuthUserChangePasswordRequest) (n p : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.Password' = p ∧ req.HashedPassword' = [] ∧
      req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserChangePasswordRequest (GF := GF)).send inp (n, p) := by
  simp only [pbAuthUserChangePasswordRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

theorem pbAuthUserRevokeRoleRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserRevokeRoleRequest)
    (n r : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.Role' = r ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserRevokeRoleRequest (GF := GF)).send inp (n, r) := by
  simp only [pbAuthUserRevokeRoleRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

theorem pbAuthRoleRevokePermissionRequest_send_intro (inp : Loc)
    (req : etcdserverpb.AuthRoleRevokePermissionRequest) (r key re : GoString) :
    inp ↦ req ∗ req.Key' ↦*□ key ∗ req.RangeEnd' ↦*□ re ∗
      ⌜req.Role' = r ∧ req.unknownFields' = slice.nil ∧ key.length < 2 ^ 63 - 1 ∧
        re.length < 2 ^ 63 - 1⌝ ⊢
      |={⊤}=> (pbAuthRoleRevokePermissionRequest (GF := GF)).send inp (r, key, re) := by
  simp only [pbAuthRoleRevokePermissionRequest]
  iintro ⟨Hl, #Hk, #Hr, %Hv⟩
  imodintro
  iexists req
  iframe Hl Hk Hr
  ipureintro; exact Hv

theorem pbAuthRoleDeleteRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleDeleteRequest)
    (r : GoString) :
    inp ↦ req ∗ ⌜req.Role' = r ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthRoleDeleteRequest (GF := GF)).send inp r := by
  simp only [pbAuthRoleDeleteRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

/-- **An auth-disable request's bound** (`wireSlack`). -/
theorem pbAuthDisableRequest_wireLen (m : Unit) : (pbAuthDisableRequest (GF := GF)).wireLen m = wireSlack := rfl

/-! ## Blank laws -/

theorem pbAuthDisableResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthDisableResponse) ⊢ (pbAuthDisableResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserDeleteResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserDeleteResponse) ⊢
      (pbAuthUserDeleteResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserChangePasswordResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse) ⊢
      (pbAuthUserChangePasswordResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserRevokeRoleResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleResponse) ⊢
      (pbAuthUserRevokeRoleResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleRevokePermissionResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse) ⊢
      (pbAuthRoleRevokePermissionResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleDeleteResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleDeleteResponse) ⊢
      (pbAuthRoleDeleteResponse (GF := GF)).blank l := .rfl

end defs

end EtcdGrove
end Perennial

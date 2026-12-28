/-
**The interface of the Auth service's administration message models beyond `SetUp`'s on the client side**
(#101 item 6, 2026-12-21; as `AuthIface.lean` for `InvAuthAdmin.lean`'s models): what the client's calls
(`authClient__{AuthDisable,UserDelete,UserChangePassword,UserRevokeRole,RoleRevokePermission,RoleDelete}.lean`)
and the generated stubs (`etcdserverpb/authClient__*.lean`) use of them:

- **Producer laws** (`*_send_intro`): the client's request literal (`inp ↦ req`, no unknown fields;
  `RoleRevokePermission`'s `Key` and `RangeEnd` read-only slices) is the model's `send` at the content of its
  fields.
- **Size laws** (`*_wireLen_lt`, in `AuthAdminCodec.lean`, the codec's owner of size reasoning).
- **Blank laws** (`*_blank_intro`): the stub's zero reply is the model's `blank`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
public import Proof.go_etcd_io.etcd.client.v3.AuthAdminCodec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## Producer laws -/

theorem pbAuthDisableRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthDisableRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthDisableRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbAuthDisableRequest]
  iintro ⟨Hl, %Hv⟩
  have hu : req.unknownFields' = slice.nil := Hv
  have hsz : authDisableReqSize ⟨[]⟩ < grpcMsgMax := by change 0 < grpcMsgMax; decide
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · iapply (authDisableReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthUserDeleteRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserDeleteRequest)
    (n : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.unknownFields' = slice.nil ∧
      authUserDeleteReqSize ⟨n, []⟩ < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthUserDeleteRequest (GF := GF)).send inp ⟨n, []⟩ := by
  simp only [pbAuthUserDeleteRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, hu, hsz⟩ := Hv
  have e : (⟨req.Name', []⟩ : AuthUserDeleteReqC) = ⟨n, []⟩ := by rw [h1]
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · rw [← e]
    iapply (authUserDeleteReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthUserChangePasswordRequest_send_intro (inp : Loc)
    (req : etcdserverpb.AuthUserChangePasswordRequest) (n p : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.Password' = p ∧ req.HashedPassword' = [] ∧
      req.unknownFields' = slice.nil ∧
      authUserChangePasswordReqSize ⟨n, p, [], []⟩ < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthUserChangePasswordRequest (GF := GF)).send inp ⟨n, p, [], []⟩ := by
  simp only [pbAuthUserChangePasswordRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, h2, h3, hu, hsz⟩ := Hv
  have e : (⟨req.Name', req.Password', req.HashedPassword', []⟩ : AuthUserChangePasswordReqC) = ⟨n, p, [], []⟩ := by rw [h1, h2, h3]
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · rw [← e]
    iapply (authUserChangePasswordReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthUserRevokeRoleRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserRevokeRoleRequest)
    (n r : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.Role' = r ∧ req.unknownFields' = slice.nil ∧
      authUserRevokeRoleReqSize ⟨n, r, []⟩ < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthUserRevokeRoleRequest (GF := GF)).send inp ⟨n, r, []⟩ := by
  simp only [pbAuthUserRevokeRoleRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, h2, hu, hsz⟩ := Hv
  have e : (⟨req.Name', req.Role', []⟩ : AuthUserRevokeRoleReqC) = ⟨n, r, []⟩ := by rw [h1, h2]
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · rw [← e]
    iapply (authUserRevokeRoleReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthRoleRevokePermissionRequest_send_intro (inp : Loc)
    (req : etcdserverpb.AuthRoleRevokePermissionRequest) (r key re : GoString) :
    inp ↦ req ∗ req.Key' ↦*□ key ∗ req.RangeEnd' ↦*□ re ∗
      ⌜req.Role' = r ∧ req.unknownFields' = slice.nil ∧
      authRoleRevokePermissionReqSize ⟨r, key, re, []⟩ < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthRoleRevokePermissionRequest (GF := GF)).send inp ⟨r, key, re, []⟩ := by
  simp only [pbAuthRoleRevokePermissionRequest]
  iintro ⟨Hl, #Hk, #Hr, %Hv⟩
  obtain ⟨h1, hu, hsz⟩ := Hv
  have e : (⟨req.Role', key, re, []⟩ : AuthRoleRevokePermissionReqC) = ⟨r, key, re, []⟩ := by rw [h1]
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · rw [← e]
    iapply (authRoleRevokePermissionReqOwnC_intro inp req DFrac.discard DFrac.discard (DFrac.own 1) _ _ [] (ufWire_nil _))
    iframe Hl Hk Hr
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthRoleDeleteRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleDeleteRequest)
    (r : GoString) :
    inp ↦ req ∗ ⌜req.Role' = r ∧ req.unknownFields' = slice.nil ∧
      authRoleDeleteReqSize ⟨r, []⟩ < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthRoleDeleteRequest (GF := GF)).send inp ⟨r, []⟩ := by
  simp only [pbAuthRoleDeleteRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, hu, hsz⟩ := Hv
  have e : (⟨req.Role', []⟩ : AuthRoleDeleteReqC) = ⟨r, []⟩ := by rw [h1]
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · rw [← e]
    iapply (authRoleDeleteReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

/-! ## Blank laws -/

theorem pbAuthDisableResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthDisableResponse) ⊢ (pbAuthDisableResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserDeleteResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserDeleteResponse) ⊢ (pbAuthUserDeleteResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserChangePasswordResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse) ⊢ (pbAuthUserChangePasswordResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserRevokeRoleResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleResponse) ⊢ (pbAuthUserRevokeRoleResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleRevokePermissionResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse) ⊢ (pbAuthRoleRevokePermissionResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleDeleteResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleDeleteResponse) ⊢ (pbAuthRoleDeleteResponse (GF := GF)).blank l := .rfl

end defs

end EtcdGrove
end Perennial

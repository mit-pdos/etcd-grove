/-
**The interface of the Auth service's grpc message models on the client side** (#81 step S-B, helper s8k,
2026-12-05; as `KVIface.lean`): what the client's admin calls (`authClient__{UserAdd,UserGrantRole,RoleAdd,
RoleGrantPermission,AuthEnable,Authenticate}.lean`), the generated stubs (`etcdserverpb/authClient__*.lean`)
and `Client.getToken` use of the request models (`InvAuthConn.lean`, `InvClientAuth.lean`) and of their
replies' models:

- **Producer laws** (`*_send_intro`): the client's request literal (`inp ↦ req`, its fields as the model
  reads them, no unknown fields; `UserAdd`'s `Options` and `RoleGrantPermission`'s `Perm` the client's own
  literals) is the model's `send`.
- **Blank laws** (`*_blank_intro`): the stub's zero reply is the model's `blank`.
- **Reader law** (`pbAuthenticateResponse_recv_view`): the received reply holds its token, read-only.

Proved again for the restated `pb*U` in `AuthIfaceU.lean`; at the switch those proofs replace these.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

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

theorem pbAuthUserAddRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserAddRequest)
    (o : authpb.UserAddOptions) (n p : GoString) :
    inp ↦ req ∗ req.Options' ↦ o ∗
      ⌜req.Name' = n ∧ req.Password' = p ∧ req.HashedPassword' = [] ∧ req.unknownFields' = slice.nil ∧
        o.NoPassword' = false ∧ o.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserAddRequest (GF := GF)).send inp ⟨n, p⟩ := by
  iintro ⟨Hl, Ho, %Hv⟩
  obtain ⟨hn, hp, hh, hu, hno, hou⟩ := Hv
  rcases o with ⟨st, np, uf, sc⟩
  simp only at hno hou
  subst hno hou
  imod auth.userOptsIs_freeze ⊤ req.Options' st false slice.nil [] sc $$ [Ho] with #Hoi
  · iframe Ho; iapply ownSlice_nil
  imodintro
  simp only [pbAuthUserAddRequest]
  iexists req
  iframe Hl
  isplitr
  · ipureintro; exact ⟨hn, hp, hh, hu⟩
  unfold userOptsFalse auth.userOptsAt
  iexists some []
  iframe Hoi
  ipureintro; exact auth.userOptsUfOk_empty

theorem pbAuthUserGrantRoleRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserGrantRoleRequest)
    (u r : GoString) :
    inp ↦ req ∗ ⌜req.User' = u ∧ req.Role' = r ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserGrantRoleRequest (GF := GF)).send inp (u, r) := by
  simp only [pbAuthUserGrantRoleRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

theorem pbAuthRoleAddRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleAddRequest) (n : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthRoleAddRequest (GF := GF)).send inp n := by
  simp only [pbAuthRoleAddRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

theorem pbAuthRoleGrantPermissionRequest_send_intro (inp : Loc)
    (req : etcdserverpb.AuthRoleGrantPermissionRequest) (pv : authpb.Permission) (n : GoString) (ty : w32)
    (key re : GoString) :
    inp ↦ req ∗ req.Perm' ↦ pv ∗ pv.Key' ↦*□ key ∗ pv.RangeEnd' ↦*□ re ∗
      ⌜req.Name' = n ∧ req.unknownFields' = slice.nil ∧ pv.PermType' = ty ∧ pv.unknownFields' = slice.nil ∧
        key.length < 2 ^ 63 - 1⌝ ⊢
      |={⊤}=> (pbAuthRoleGrantPermissionRequest (GF := GF)).send inp (n, ⟨ty, key, re⟩) := by
  iintro ⟨Hl, Hp, #Hk, #Hr, %Hv⟩
  obtain ⟨hn, hu, hty, hpu, hk⟩ := Hv
  ihave %Hpn := typedPointsto_not_null _ _ _ $$ Hp
  rcases pv with ⟨st, pt, k, r, uf, sc⟩
  simp only at hty hpu
  subst hty hpu
  imod auth.ownPermW_freeze ⊤ req.Perm' ⟨pt, key, re⟩ st k r slice.nil [] sc $$ [Hp] with #Hpw
  · iframe Hp Hk Hr
    isplitr
    · ipureintro; exact ⟨Hpn, hk⟩
    isplitl
    · iapply ownSlice_nil
    ipureintro; exact ufWire_nil _
  imodintro
  simp only [pbAuthRoleGrantPermissionRequest]
  iexists req
  iframe Hl
  isplitr
  · ipureintro; exact ⟨hn, hu⟩
  iexact Hpw

theorem pbAuthEnableRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthEnableRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢ |={⊤}=> (pbAuthEnableRequest (GF := GF)).send inp () := by
  simp only [pbAuthEnableRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

theorem pbAuthenticateRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthenticateRequest) (n p : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.Password' = p ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthenticateRequest (GF := GF)).send inp (n, p) := by
  simp only [pbAuthenticateRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact Hv

/-- **An auth-enable request's bound** (`wireSlack`). -/
theorem pbAuthEnableRequest_wireLen (m : Unit) : (pbAuthEnableRequest (GF := GF)).wireLen m = wireSlack := rfl

/-! ## Blank laws -/

theorem pbAuthUserAddResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserAddResponse) ⊢ (pbAuthUserAddResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserGrantRoleResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserGrantRoleResponse) ⊢
      (pbAuthUserGrantRoleResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleAddResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleAddResponse) ⊢ (pbAuthRoleAddResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleGrantPermissionResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionResponse) ⊢
      (pbAuthRoleGrantPermissionResponse (GF := GF)).blank l := .rfl

theorem pbAuthEnableResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthEnableResponse) ⊢ (pbAuthEnableResponse (GF := GF)).blank l := .rfl

theorem pbAuthenticateResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthenticateResponse) ⊢ (pbAuthenticateResponse (GF := GF)).blank l := .rfl

/-! ## Reader law -/

/-- **A received `AuthenticateResponse` holds its token, read-only.** -/
theorem pbAuthenticateResponse_recv_view (l : Loc) (t : GoString) :
    (pbAuthenticateResponse (GF := GF)).recv l t ⊢
      |={⊤}=> ⌜l ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthenticateResponse go!"Token" l ↦□ t := by
  simp only [pbAuthenticateResponse]
  iintro H; imodintro; iexact H

end defs

end EtcdGrove
end Perennial

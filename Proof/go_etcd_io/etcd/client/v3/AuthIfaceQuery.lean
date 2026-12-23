/-
**The interface of the auth queries' message models on the client side** (#102 item 5, 2026-12-22; as
`AuthIfaceAdmin.lean` for the administration requests): the producer laws (`*_send_intro`: the client's request literal
is the model's `send`), the size laws (`*_wireLen_lt`, `AuthQueryCodec.lean`) and the blank laws (`*_blank_intro`: the
stub's zero reply is the model's `blank`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery
public import Proof.go_etcd_io.etcd.client.v3.AuthQueryCodec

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

theorem pbAuthUserGetRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserGetRequest) (n : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserGetRequest (GF := GF)).send inp ⟨n, []⟩ := by
  simp only [pbAuthUserGetRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, hu⟩ := Hv
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact ⟨by rw [h1], hu⟩

theorem pbAuthUserListRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserListRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserListRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbAuthUserListRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; simp [Hv]

theorem pbAuthRoleGetRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleGetRequest) (n : GoString) :
    inp ↦ req ∗ ⌜req.Role' = n ∧ req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthRoleGetRequest (GF := GF)).send inp ⟨n, []⟩ := by
  simp only [pbAuthRoleGetRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, hu⟩ := Hv
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact ⟨by rw [h1], hu⟩

theorem pbAuthRoleListRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleListRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthRoleListRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbAuthRoleListRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; simp [Hv]

theorem pbAuthStatusRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthStatusRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthStatusRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbAuthStatusRequest]
  iintro ⟨Hl, %Hv⟩
  imodintro
  iexists req
  iframe Hl
  ipureintro; simp [Hv]

/-! ## Blank laws -/

theorem pbAuthUserGetResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserGetResponse) ⊢ (pbAuthUserGetResponse (GF := GF)).blank l := .rfl

theorem pbAuthUserListResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserListResponse) ⊢ (pbAuthUserListResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleGetResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleGetResponse) ⊢ (pbAuthRoleGetResponse (GF := GF)).blank l := .rfl

theorem pbAuthRoleListResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleListResponse) ⊢ (pbAuthRoleListResponse (GF := GF)).blank l := .rfl

theorem pbAuthStatusResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthStatusResponse) ⊢ (pbAuthStatusResponse (GF := GF)).blank l := .rfl

end defs

end EtcdGrove
end Perennial

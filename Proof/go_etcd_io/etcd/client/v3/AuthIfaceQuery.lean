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
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.unknownFields' = slice.nil ∧
      authUserGetReqSize ⟨n, []⟩ < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthUserGetRequest (GF := GF)).send inp ⟨n, []⟩ := by
  simp only [pbAuthUserGetRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, hu, hsz⟩ := Hv
  have e : (⟨req.Name', []⟩ : AuthUserGetReqC) = ⟨n, []⟩ := by rw [h1]
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · rw [← e]
    iapply (authUserGetReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthUserListRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthUserListRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthUserListRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbAuthUserListRequest]
  iintro ⟨Hl, %Hv⟩
  have hu : req.unknownFields' = slice.nil := Hv
  have hsz : authUserListReqSize ⟨[]⟩ < grpcMsgMax := by change 0 < grpcMsgMax; decide
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · iapply (authUserListReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthRoleGetRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleGetRequest) (n : GoString) :
    inp ↦ req ∗ ⌜req.Role' = n ∧ req.unknownFields' = slice.nil ∧
      authRoleGetReqSize ⟨n, []⟩ < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthRoleGetRequest (GF := GF)).send inp ⟨n, []⟩ := by
  simp only [pbAuthRoleGetRequest]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨h1, hu, hsz⟩ := Hv
  have e : (⟨req.Role', []⟩ : AuthRoleGetReqC) = ⟨n, []⟩ := by rw [h1]
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · rw [← e]
    iapply (authRoleGetReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthRoleListRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleListRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthRoleListRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbAuthRoleListRequest]
  iintro ⟨Hl, %Hv⟩
  have hu : req.unknownFields' = slice.nil := Hv
  have hsz : authRoleListReqSize ⟨[]⟩ < grpcMsgMax := by change 0 < grpcMsgMax; decide
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · iapply (authRoleListReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

theorem pbAuthStatusRequest_send_intro (inp : Loc) (req : etcdserverpb.AuthStatusRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢
      |={⊤}=> (pbAuthStatusRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbAuthStatusRequest]
  iintro ⟨Hl, %Hv⟩
  have hu : req.unknownFields' = slice.nil := Hv
  have hsz : authStatusReqSize ⟨[]⟩ < grpcMsgMax := by change 0 < grpcMsgMax; decide
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  isplitl [Hl Hu]
  · iapply (authStatusReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hsz⟩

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

/-
**The size laws of the auth queries' request models** (#102 item 5, 2026-12-22; as `AuthAdminCodec.lean`'s): the
content of a string of at most `2 ^ 30` bytes (`strsSizeOk`), with no unknown fields, is below `grpcMsgMax`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery
public import Proof.go_etcd_io.etcd.client.v3.AuthGrantPermCodec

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

theorem pbAuthUserGetRequest_wireLen_lt (n : GoString) (h : strsSizeOk [n]) :
    (pbAuthUserGetRequest (GF := GF)).wireLen ⟨n, []⟩ < grpcMsgMax := by
  show authUserGetReqSize ⟨n, []⟩ < grpcMsgMax
  unfold strsSizeOk at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h1 := grPerm_lenSize_le n (by omega)
  simp only [authUserGetReqSize, List.length_nil]
  unfold grpcMsgMax; omega

theorem pbAuthUserListRequest_wireLen_lt :
    (pbAuthUserListRequest (GF := GF)).wireLen ⟨[]⟩ < grpcMsgMax := by
  show authUserListReqSize ⟨[]⟩ < grpcMsgMax
  simp [authUserListReqSize, grpcMsgMax]

theorem pbAuthRoleGetRequest_wireLen_lt (n : GoString) (h : strsSizeOk [n]) :
    (pbAuthRoleGetRequest (GF := GF)).wireLen ⟨n, []⟩ < grpcMsgMax := by
  show authRoleGetReqSize ⟨n, []⟩ < grpcMsgMax
  unfold strsSizeOk at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h1 := grPerm_lenSize_le n (by omega)
  simp only [authRoleGetReqSize, List.length_nil]
  unfold grpcMsgMax; omega

theorem pbAuthRoleListRequest_wireLen_lt :
    (pbAuthRoleListRequest (GF := GF)).wireLen ⟨[]⟩ < grpcMsgMax := by
  show authRoleListReqSize ⟨[]⟩ < grpcMsgMax
  simp [authRoleListReqSize, grpcMsgMax]

theorem pbAuthStatusRequest_wireLen_lt :
    (pbAuthStatusRequest (GF := GF)).wireLen ⟨[]⟩ < grpcMsgMax := by
  show authStatusReqSize ⟨[]⟩ < grpcMsgMax
  simp [authStatusReqSize, grpcMsgMax]

end defs

end EtcdGrove
end Perennial

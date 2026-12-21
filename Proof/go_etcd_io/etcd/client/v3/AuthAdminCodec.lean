/-
**The size laws of the Auth service's administration request models** (#101 item 6, 2026-12-21; moved out of
`AuthIfaceAdmin.lean` so that the size reasoning stays in a codec file, `etc/bounds-allow.txt`): the content of
strings totalling at most `2 ^ 30` bytes (`strsSizeOk`), with no unknown fields, is below `grpcMsgMax`, by the
instances' size functions and `grPerm_lenSize_le`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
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

/-! ## Size laws -/

theorem pbAuthDisableRequest_wireLen_lt :
    (pbAuthDisableRequest (GF := GF)).wireLen ⟨[]⟩ < grpcMsgMax := by
  show authDisableReqSize ⟨[]⟩ < grpcMsgMax
  simp [authDisableReqSize, grpcMsgMax]

theorem pbAuthUserDeleteRequest_wireLen_lt (n : GoString) (h : strsSizeOk [n]) :
    (pbAuthUserDeleteRequest (GF := GF)).wireLen ⟨n, []⟩ < grpcMsgMax := by
  show authUserDeleteReqSize ⟨n, []⟩ < grpcMsgMax
  unfold strsSizeOk at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h1 := grPerm_lenSize_le n (by omega)
  simp only [authUserDeleteReqSize, List.length_nil]
  unfold grpcMsgMax; omega

theorem pbAuthUserChangePasswordRequest_wireLen_lt (n p : GoString) (h : strsSizeOk [n, p]) :
    (pbAuthUserChangePasswordRequest (GF := GF)).wireLen ⟨n, p, [], []⟩ < grpcMsgMax := by
  show authUserChangePasswordReqSize ⟨n, p, [], []⟩ < grpcMsgMax
  unfold strsSizeOk at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h1 := grPerm_lenSize_le n (by omega)
  have h2 := grPerm_lenSize_le p (by omega)
  have h3 := grPerm_lenSize_le [] (by simp)
  simp only [authUserChangePasswordReqSize, List.length_nil] at h3 ⊢
  unfold grpcMsgMax; omega

theorem pbAuthUserRevokeRoleRequest_wireLen_lt (n r : GoString) (h : strsSizeOk [n, r]) :
    (pbAuthUserRevokeRoleRequest (GF := GF)).wireLen ⟨n, r, []⟩ < grpcMsgMax := by
  show authUserRevokeRoleReqSize ⟨n, r, []⟩ < grpcMsgMax
  unfold strsSizeOk at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h1 := grPerm_lenSize_le n (by omega)
  have h2 := grPerm_lenSize_le r (by omega)
  simp only [authUserRevokeRoleReqSize, List.length_nil]
  unfold grpcMsgMax; omega

theorem pbAuthRoleRevokePermissionRequest_wireLen_lt (r key re : GoString) (h : strsSizeOk [r, key, re]) :
    (pbAuthRoleRevokePermissionRequest (GF := GF)).wireLen ⟨r, key, re, []⟩ < grpcMsgMax := by
  show authRoleRevokePermissionReqSize ⟨r, key, re, []⟩ < grpcMsgMax
  unfold strsSizeOk at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h1 := grPerm_lenSize_le r (by omega)
  have h2 := grPerm_lenSize_le key (by omega)
  have h3 := grPerm_lenSize_le re (by omega)
  simp only [authRoleRevokePermissionReqSize, List.length_nil]
  unfold grpcMsgMax; omega

theorem pbAuthRoleDeleteRequest_wireLen_lt (r : GoString) (h : strsSizeOk [r]) :
    (pbAuthRoleDeleteRequest (GF := GF)).wireLen ⟨r, []⟩ < grpcMsgMax := by
  show authRoleDeleteReqSize ⟨r, []⟩ < grpcMsgMax
  unfold strsSizeOk at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h1 := grPerm_lenSize_le r (by omega)
  simp only [authRoleDeleteReqSize, List.length_nil]
  unfold grpcMsgMax; omega

end defs

end EtcdGrove
end Perennial

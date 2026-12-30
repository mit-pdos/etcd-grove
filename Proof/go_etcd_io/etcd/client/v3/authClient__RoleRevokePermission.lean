/-
Proof of `Spec/go_etcd_io/etcd/client/v3/authClient__RoleRevokePermission.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.authClient__RoleRevokePermission
public import Spec.go_etcd_io.etcd.client.v3.retryAuthClient__RoleRevokePermission
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Proof.go_etcd_io.etcd.client.v3.AuthIfaceAdmin

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem authClient.RoleRevokePermission.wp_proof
    (wp_retry : retryAuthClient.RoleRevokePermission.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    authClient.RoleRevokePermission.spec (GF := GF) (hG := hG) := by
  intro api conn addr ci om cd role key rangeEnd Spec Q
  wp_start as ⟨Hlt, #Hapi, #Hctx, #Hce, #Hrpc, #Hom, Hpre, %Hsz⟩
  iunfold authObjAtC at Hapi
  icases Hapi with ⟨%rac, %sl, #Hremote, #Hrac, #Hconn, #Hcopts, #Hsl⟩
  wp_auto
  wp_apply wp_string_to_bytes key as %ksl ⟨Hksl, -⟩
  try wp_auto
  wp_apply wp_string_to_bytes rangeEnd as %rsl ⟨Hrsl, -⟩
  try wp_auto
  ipersist Hksl
  ipersist Hrsl
  imod pbAuthRoleRevokePermissionRequest_send_intro (GF := GF) «$a1_ptr» _ role key rangeEnd
    $$ [«$a1» Hksl Hrsl] with Hsend
  · iframe «$a1» Hksl Hrsl
    ipureintro; exact ⟨rfl, rfl, pbAuthRoleRevokePermissionRequest_wireLen_lt (GF := GF) role key rangeEnd Hsz⟩
  iunfold callOptsAt at Hsl
  icases Hsl with ⟨%vs, #Hvs, -, #Hvok, %Hvsc⟩
  ihave Hpre := adminReqPre_of (GF := GF) vs _ Hvsc $$ Hpre
  wp_apply wp_retry rac conn addr Spec Q ci om cd «$a1_ptr» ⟨role, key, rangeEnd, []⟩ sl vs
    $$ [Hlt Hsend Hpre] as %resp %err ⟨Hlt, -, Hres⟩
  · iframe #
    iframe
    try (ipureintro; exact pbAuthRoleRevokePermissionRequest_wireLen_lt role key rangeEnd Hsz)
  iunfold authCallOut at Hres
  icases Hres with (⟨%Herr, Hq⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · subst Herr
    ihave #Hse0 := go_etcd_io.etcd.cache.v3.statusErrOk_nil (GF := GF)
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse0
    wp_apply wp_ContextError ci cd GoInterface.nil mC $$ [$Hse0 $HmC] as %err' ⟨%Herr', -, -⟩
    · iframe #; ipureintro; exact fun h => (h rfl).elim
    obtain ⟨H1, -⟩ := Herr'
    rw [H1 rfl]
    iapply HΦ
    iframe Hlt
    unfold authCallOut
    ileft
    iframe
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    ihave #Hcl' := Hclw $$ Hcl
    iapply HΦ
    iframe Hlt
    unfold authCallOut
    iright
    iframe #
    ipureintro
    exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩

end proof

end EtcdGrove
end Perennial

/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.needAdminPermission
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem apply.needAdminPermission.wp_proof :
    apply.needAdminPermission.spec (GF := GF) (hG := hG) := by
  intro p rq
  wp_start as #Hr
  iunfold apply.internalRaftRequestIs at Hr
  simp only [apply.presentIs]
  icases Hr with ⟨%Hpn, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%l1, #F1, %H1⟩, ⟨%l2, #F2, %H2⟩, -, -, ⟨%l3, #F3, H3⟩, ⟨%l4, #F4, H4⟩, -,
    ⟨%l5, #F5, H5⟩, ⟨%l6, #F6, H6⟩, ⟨%l7, #F7, H7⟩, ⟨%l12, #F12, %H12⟩, ⟨%l13, #F13, %H13⟩,
    ⟨%l8, #F8, H8⟩, ⟨%l11, #F11, H11⟩, -, ⟨%l9, #F9, H9⟩, ⟨%l10, #F10, H10⟩, -, -, -, -⟩
  ihave %H3 := apply.optReqIs_nil l3 rq.authUserAdd _ apply.authUserAddIs_nn $$ H3
  ihave %H8 := apply.optReqIs_nil l8 rq.authRoleAdd _ apply.authRoleAddIs_nn $$ H8
  ihave %H6 := apply.optReqIs_nil l6 rq.authUserGrantRole _ apply.authUserGrantRoleIs_nn $$ H6
  ihave %H9 := apply.optReqIs_nil l9 rq.authRoleGrantPermission _ apply.authRoleGrantPermissionIs_nn $$ H9
  ihave %H4 := apply.optReqIs_nil l4 rq.authUserDelete _ apply.authUserDeleteIs_nn $$ H4
  replace H4 : l4 ≠ null ↔ rq.authUserDelete.isSome = true := by
    cases h : rq.authUserDelete <;> simp_all
  ihave %H5 := apply.optReqIs_nil l5 rq.authUserChangePassword _ apply.authUserChangePasswordIs_nn $$ H5
  replace H5 : l5 ≠ null ↔ rq.authUserChangePassword.isSome = true := by
    cases h : rq.authUserChangePassword <;> simp_all
  ihave %H7 := apply.optReqIs_nil l7 rq.authUserRevokeRole _ apply.authUserRevokeRoleIs_nn $$ H7
  replace H7 : l7 ≠ null ↔ rq.authUserRevokeRole.isSome = true := by
    cases h : rq.authUserRevokeRole <;> simp_all
  ihave %H11 := apply.optReqIs_nil l11 rq.authRoleDelete _ apply.authRoleDeleteIs_nn $$ H11
  replace H11 : l11 ≠ null ↔ rq.authRoleDelete.isSome = true := by
    cases h : rq.authRoleDelete <;> simp_all
  ihave %H10 := apply.optReqIs_nil l10 rq.authRoleRevokePermission _ apply.authRoleRevokePermissionIs_nn $$ H10
  replace H10 : l10 ≠ null ↔ rq.authRoleRevokePermission.isSome = true := by
    cases h : rq.authRoleRevokePermission <;> simp_all
  replace H6 : l6 ≠ null ↔ rq.authUserGrantRole.isSome = true := by
    cases h : rq.authUserGrantRole <;> simp_all
  replace H9 : l9 ≠ null ↔ rq.authRoleGrantPermission.isSome = true := by
    cases h : rq.authRoleGrantPermission <;> simp_all
  replace H3 : l3 ≠ null ↔ rq.authUserAdd.isSome = true := by
    cases h : rq.authUserAdd <;> simp_all
  replace H8 : l8 ≠ null ↔ rq.authRoleAdd.isSome = true := by
    cases h : rq.authRoleAdd <;> simp_all
  wp_auto
  by_cases h1 : l1 = null
  case neg =>
    simp only [h1, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H1.1 h1]
  simp only [h1, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h2 : l2 = null
  case neg =>
    simp only [h2, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H2.1 h2]
  simp only [h2, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h3 : l3 = null
  case neg =>
    simp only [h3, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H3.1 h3]
  simp only [h3, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h4 : l4 = null
  case neg =>
    simp only [h4, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H4.1 h4]
  simp only [h4, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h5 : l5 = null
  case neg =>
    simp only [h5, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H5.1 h5]
  simp only [h5, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h6 : l6 = null
  case neg =>
    simp only [h6, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H6.1 h6]
  simp only [h6, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h7 : l7 = null
  case neg =>
    simp only [h7, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H7.1 h7]
  simp only [h7, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h8 : l8 = null
  case neg =>
    simp only [h8, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H8.1 h8]
  simp only [h8, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h9 : l9 = null
  case neg =>
    simp only [h9, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H9.1 h9]
  simp only [h9, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h10 : l10 = null
  case neg =>
    simp only [h10, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H10.1 h10]
  simp only [h10, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h11 : l11 = null
  case neg =>
    simp only [h11, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H11.1 h11]
  simp only [h11, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h12 : l12 = null
  case neg =>
    simp only [h12, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H12.1 h12]
  simp only [h12, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  by_cases h13 : l13 = null
  case neg =>
    simp only [h13, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply HΦ; ipureintro; simp [apply.needAdminPermission, H13.1 h13]
  simp only [h13, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
  wp_auto
  iapply HΦ; ipureintro
  simp_all [apply.needAdminPermission]

end proof

end EtcdGrove
end Perennial

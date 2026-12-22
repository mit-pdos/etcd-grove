/-
**The base chain's auth applier's auth queries** (`QuerySpecs.lean`; #102 item 5, 2026-12-22), over the backend
applier's: `UserList`, `RoleList` and `AuthStatus` are promoted through the quota applier; `UserGet` and `RoleGet` check
the principal at the latest state (`IsAdminPermitted`; `RoleGet` also `HasRole`, under the batch lock), and refuse with an
empty reply.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QueryLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem authApplierV3.UserList.wp_proofQuery (hB : applierV3backend.UserList.querySpec (GF := GF) (hG := hG)) :
    authApplierV3.UserList.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W L p r log hs info hM hsplit
  iintro %Φ ⟨#Hpkg, #Hq, Htt, Hkv, Hi, Ho, HW⟩ HΦ
  iunfold queryBase at Hq
  icases Hq with ⟨%opts, %pq, %pb, #Hap, #Has, #Hqb, #Hbo, #Hb, #HsL, #Hst⟩
  ihave #Hbs : backendAuthStepsX E pb X W G $$ []
  · iunfold backendAuthStepsX; iexists opts; iframe Hbo Hst
  rw [method_unfold (t := go.GoType.PointerType authApplierV3.ty)]
  wp_call
  wp_auto
  rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
  wp_call
  wp_auto
  iapply (hB G E Ch γa X W pb r log hs hM) $$ [Htt Hkv Ho HW]
  · iframe Hpkg Hb Hbs Htt Hkv Ho HW
  iintro !> %resp %err ⟨Htt, Hkv, Ho, HW, #Hret⟩
  iapply HΦ
  iframe Htt Hkv Ho HW
  isplitl [Hi]
  · iexists info; iexact Hi
  iapply queryRet_out hs [] .userList resp err (fun _ _ => by simp [auth.AuthQuery.isList, auth.authQueryMay]) $$ Hret

theorem authApplierV3.RoleList.wp_proofQuery (hB : applierV3backend.RoleList.querySpec (GF := GF) (hG := hG)) :
    authApplierV3.RoleList.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W L p r log hs Pre Q Post info hM hG hsplit
  iintro %Φ ⟨#Hpkg, #Hq, Htt, Hkv, Hw1, Hw2, Hi, Ho, HW⟩ HΦ
  iunfold queryBase at Hq
  icases Hq with ⟨%opts, %pq, %pb, #Hap, #Has, #Hqb, #Hbo, #Hb, #HsL, #Hst⟩
  ihave #Hbs : backendAuthStepsX E pb X W G $$ []
  · iunfold backendAuthStepsX; iexists opts; iframe Hbo Hst
  rw [method_unfold (t := go.GoType.PointerType authApplierV3.ty)]
  wp_call
  wp_auto
  rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
  wp_call
  wp_auto
  iapply (hB G E Ch γa X W pb r log hs Pre Q Post hM hG) $$ [Htt Hkv Hw1 Hw2 Ho HW]
  · iframe Hpkg Hb Hbs Htt Hkv Hw1 Hw2 Ho HW
  iintro !> %resp %err ⟨Htt, Hkv, HPP, Ho, HW, #Hret⟩
  iapply HΦ
  iframe Htt Hkv HPP Ho HW
  isplitl [Hi]
  · iexists info; iexact Hi
  iapply queryRet_out hs [] .roleList resp err (fun _ _ => by simp [auth.AuthQuery.isList, auth.authQueryMay]) $$ Hret

theorem authApplierV3.AuthStatus.wp_proofQuery (hB : applierV3backend.AuthStatus.querySpec (GF := GF) (hG := hG)) :
    authApplierV3.AuthStatus.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W L p log hs info hM hsplit
  iintro %Φ ⟨#Hpkg, #Hq, Htt, Hkv, Hi, Ho, HW⟩ HΦ
  iunfold queryBase at Hq
  icases Hq with ⟨%opts, %pq, %pb, #Hap, #Has, #Hqb, #Hbo, #Hb, #HsL, #Hst⟩
  ihave #Hbs : backendAuthStepsX E pb X W G $$ []
  · iunfold backendAuthStepsX; iexists opts; iframe Hbo Hst
  rw [method_unfold (t := go.GoType.PointerType authApplierV3.ty)]
  wp_call
  wp_auto
  rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
  wp_call
  wp_auto
  iapply (hB G E Ch γa X W pb log hs hM) $$ [Htt Hkv Ho HW]
  · iframe Hpkg Hb Hbs Htt Hkv Ho HW
  iintro !> %resp %err ⟨Htt, Hkv, Ho, HW, #Hret⟩
  iapply HΦ
  iframe Htt Hkv Ho HW
  isplitl [Hi]
  · iexists info; iexact Hi
  iapply queryRet_out hs [] .authStatus resp err (fun _ _ => by simp [auth.AuthQuery.isList, auth.authQueryMay]) $$ Hret

theorem authApplierV3.UserGet.wp_proofQuery (hB : applierV3backend.UserGet.querySpec (GF := GF) (hG := hG)) :
    authApplierV3.UserGet.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W L p r name log hs info hM hsplit
  wp_start as ⟨#Hq, #Hr, Htt, Hkv, Hi, Ho, HW⟩
  iunfold queryBase at Hq
  icases Hq with ⟨%opts, %pq, %pb, #Hap, #Has, #Hqb, #Hbo, #Hb, #HsL, #Hst⟩
  ihave #Hbs : backendAuthStepsX E pb X W G $$ []
  · iunfold backendAuthStepsX; iexists opts; iframe Hbo Hst
  ihave #Hr' := Hr
  iunfold auth.userGetReqIs at Hr'
  icases Hr' with ⟨%Hrn, #HN⟩
  iunfold isAuthStoreL at HsL
  icases HsL with ⟨%sti, %Hsti, -, -, -, #HAdmin, -⟩
  wp_auto
  rw [Hsti]
  icases kvOwn_rd E log $$ Hkv with ⟨Hrd, Hkv⟩
  ihave ⟨HL, Hback⟩ := hsplit hs $$ [Ho HW]
  · iframe Ho HW
  wp_apply HAdmin $$ [$Hi $Hrd $HL] as %err ⟨Hi, Hrd, HL, #HeA, %Hv⟩
  ihave ⟨Ho, HW⟩ := Hback $$ HL
  ihave Hkv := Hkv $$ Hrd
  rw [hM] at Hv
  simp only [auth.adminVerdictL] at Hv
  cases err with
  | nil =>
    wp_auto
    rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
    wp_call
    wp_auto
    wp_apply (hB G E Ch γa X W pb r name log hs hM) $$ [Htt Hkv Ho HW] as %resp %err' ⟨Htt, Hkv, Ho, HW, #Hret⟩
    · iframe Hpkg Hb Hbs Hr Htt Hkv Ho HW
    wp_auto
    iapply HΦ
    iframe Htt Hkv Ho HW
    isplitl [Hi]
    · iexists info; iexact Hi
    iapply queryRet_out hs info.Username' (.userGet name) resp err' (fun sta hsta _ => Or.inl ((auth.adminOk_rev _ _ _ _).1 ((Hv sta hsta).1 rfl))) $$ Hret
  | ok e' =>
    wp_auto
    by_cases hn : name = info.Username'
    · simp only [hn, _root_.decide_true, Bool.not_true]
      wp_auto
      rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
      wp_call
      wp_auto
      wp_apply (hB G E Ch γa X W pb r name log hs hM) $$ [Htt Hkv Ho HW] as %resp %err' ⟨Htt, Hkv, Ho, HW, #Hret⟩
      · iframe Hpkg Hb Hbs Hr Htt Hkv Ho HW
      wp_auto
      iapply HΦ
      iframe Htt Hkv Ho HW
      isplitl [Hi]
      · iexists info; iexact Hi
      iapply queryRet_out hs info.Username' (.userGet name) resp err' (fun sta hsta _ => Or.inr hn.symm) $$ Hret
    simp only [hn, decide_false, Bool.not_false]
    iapply wp_fupd
    wp_auto
    irename «$r0» => Hresp
    generalize «$r0_ptr» = resp at *
    imod userGetResp_empty resp $$ Hresp with ⟨%Hnn, #Hro⟩
    ihave #HeI := authApplyErrIs_apply _ $$ HeA
    imodintro
    iapply HΦ
    iframe Htt Hkv Ho HW
    isplitl [Hi]
    · iexists _; iexact Hi
    iunfold queryRet
    iframe HeI
    isplitr
    · ipureintro; intro _; exact Hnn
    isplitr
    · iunfold queryRespRo; iunfold adminRespRo; iright; iexact Hro
    iunfold queryOut; ileft
    isplitr
    · ipureintro; intro h; cases h
    iunfold authApplyErrIs at HeA
    icases HeA with ⟨-, #HeV⟩
    iapply authErrVarAnyIs_of_authErrVarIs _ $$ HeV

theorem authApplierV3.RoleGet.wp_proofQuery (hB : applierV3backend.RoleGet.querySpec (GF := GF) (hG := hG)) :
    authApplierV3.RoleGet.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W L p r role log hs Pre Q Post info hM hG hsv hsplit
  wp_start as ⟨#Hq, #Hr, Htt, Hkv, Hw1, Hw2, Hi, Ho, HW⟩
  iunfold queryBase at Hq
  icases Hq with ⟨%opts, %pq, %pb, #Hap, #Has, #Hqb, #Hbo, #Hb, #HsL, #Hst⟩
  ihave #Hbs : backendAuthStepsX E pb X W G $$ []
  · iunfold backendAuthStepsX; iexists opts; iframe Hbo Hst
  ihave #Hr' := Hr
  iunfold auth.roleGetReqIs at Hr'
  icases Hr' with ⟨%Hrn, #HN⟩
  iunfold isAuthStoreL at HsL
  icases HsL with ⟨%sti, %Hsti, -, -, -, #HAdmin, -⟩
  wp_auto
  rw [Hsti]
  icases mPreRest_rd E log Pre Q Post $$ Hkv with ⟨Hrd, Hkv⟩
  ihave ⟨HL, Hback⟩ := hsplit hs $$ [Ho HW]
  · iframe Ho HW
  wp_apply HAdmin $$ [$Hi $Hrd $HL] as %err ⟨Hi, Hrd, HL, #HeA, %Hv⟩
  ihave ⟨Ho, HW⟩ := Hback $$ HL
  ihave Hkv := Hkv $$ Hrd
  rw [hM] at Hv
  simp only [auth.adminVerdictL] at Hv
  cases err with
  | nil =>
    wp_auto
    ihave ⟨Hkv, HPre⟩ := mPreRest_kvOwn E log Pre Q Post $$ Hkv
    ihave HPP : iprop(Post ∨ Pre) $$ [HPre]
    · iright; iexact HPre
    rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
    wp_call
    wp_auto
    wp_apply (hB G E Ch γa X W pb r role log hs hM hsv) $$ [Htt Hkv Ho HW] as %resp %err' ⟨Htt, Hkv, Ho, HW, #Hret⟩
    · iframe Hpkg Hb Hbs Hr Htt Hkv Ho HW
    wp_auto
    iapply HΦ
    iframe Htt Hkv HPP Ho HW
    isplitl [Hi]
    · iexists info; iexact Hi
    iapply queryRet_out hs info.Username' (.roleGet role) resp err' (fun sta hsta _ => Or.inl ((auth.adminOk_rev _ _ _ _).1 ((Hv sta hsta).1 rfl))) $$ Hret
  | ok e' =>
    wp_auto
    icases mPreRest_split E log Pre Q Post $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hcs, Hkv⟩
    ihave #HstB := Hst $$ %B
    icases isAuthStepsX_queries _ _ _ _ _ _ _ _ _ $$ HstB with ⟨%ai, %Hai, #HQ⟩
    obtain rfl : sti = ai := by first | (rw [Hsti] at Hai; cases Hai; rfl) | (cases Hai; rfl)
    iunfold isAuthQueriesX at HQ
    ihave #HRd := HQ $$ %(.hasRole info.Username' role) %hs %Pre %Q %Post %(And.intro (fun _ => hG) (And.intro ⟨γa, hM⟩ trivial))
    isimp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, ↓reduceIte] at HRd
    icases Ho with ⟨Hfu, HX⟩
    icases (authOwnFu_mode _ hs hM).1 $$ Hfu with ⟨Ho, Hfuel⟩
    (try rw [Hsti])
    wp_apply HRd $$ [$HRD $Ho $HX $HW $Hw1 $Hw2 $Hcs] as %v ⟨HPost, HRD, Ho, HX, HW, %sta, %Hl, %b, %hb⟩
    obtain ⟨hv, hb⟩ := hb
    subst hv
    wp_auto
    ihave Hkv := Hkv $$ HRD Hsw
    ihave HPP : iprop(Post ∨ Pre) $$ [HPost]
    · ileft; iexact HPost
    ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
    ihave Ho : iprop(auth.authOwnFu γa hs ∗ X hs) $$ [Hfu HX]
    · iframe Hfu HX
    cases b
    · simp only [Bool.not_false]
      iapply wp_fupd
      wp_auto
      irename «$r0» => Hresp
      generalize «$r0_ptr» = resp at *
      imod roleGetResp_empty resp $$ Hresp with ⟨%Hnn, #Hro⟩
      ihave #HeI := authApplyErrIs_apply _ $$ HeA
      imodintro
      iapply HΦ
      iframe Htt Hkv HPP Ho HW
      isplitl [Hi]
      · iexists _; iexact Hi
      iunfold queryRet
      iframe HeI
      isplitr
      · ipureintro; intro _; exact Hnn
      isplitr
      · iunfold queryRespRo; iunfold adminRespRo; iright; iexact Hro
      iunfold queryOut; ileft
      isplitr
      · ipureintro; intro h; cases h
      iunfold authApplyErrIs at HeA
      icases HeA with ⟨-, #HeV⟩
      iapply authErrVarAnyIs_of_authErrVarIs _ $$ HeV
    · simp only [Bool.not_true]
      wp_auto
      rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
      wp_call
      wp_auto
      wp_apply (hB G E Ch γa X W pb r role log hs hM hsv) $$ [Htt Hkv Ho HW] as %resp %err' ⟨Htt, Hkv, Ho, HW, #Hret⟩
      · iframe Hpkg Hb Hbs Hr Htt Hkv Ho HW
      wp_auto
      iapply HΦ
      iframe Htt Hkv HPP Ho HW
      isplitl [Hi]
      · iexists info; iexact Hi
      iapply queryRet_out hs info.Username' (.roleGet role) resp err' (fun sta' hsta _ => by
          obtain rfl : sta = sta' := Option.some.inj (Hl.symm.trans hsta)
          exact Or.inr (hb.1 rfl)) $$ Hret

end apply
end EtcdGrove
end Perennial

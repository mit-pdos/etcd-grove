/-
**The backend applier's auth queries** (`QuerySpecs.lean`; #102 item 5, 2026-12-22), over `newHeader` and the auth
store's reads (`isAuthQueriesX`): the reply completed with its header, and frozen.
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

theorem applierV3backend.UserGet.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserGet.querySpec (GF := GF) (hG := hG) := by
  intro G BLq E Ch γa X W p r name log hs hM
  wp_start as ⟨#Hb, #Hs, #Hr, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  icases (authOwnFu_mode _ hs hM).1 $$ Hfu with ⟨Ho, Hfuel⟩
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendQueriesX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  iunfold storeQueriesX at Hst
  icases Hst with ⟨%ai, %Hai, #HQ⟩
  ihave #HQ := HQ $$ %B
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := isAuthQueriesX_read hM (.userGet r name) rfl hs $$ HQ
  isimp only [StoreRd.req, StoreRd.call, StoreRd.method, StoreRd.out] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW] as %v ⟨HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  · iexact Hr
  subst hv
  wp_auto
  have hcase : (sta.users.lookup name) = none ∨ ∃ a, (sta.users.lookup name) = some a := by
    cases (sta.users.lookup name) <;> simp
  rcases hcase with hcs | ⟨a0, hcs⟩
  · -- absent: an error and no response
    irevert Hout
    simp only [auth.userGetOut, hcs]
    iintro ⟨%Hr0, #He⟩
    subst Hr0
    icases authErrOf_ret _ err $$ [$Hpkg $He] with ⟨#HeI, #HeV, %Hen⟩
    wp_if_destruct
    rotate_left
    · exact absurd rfl Hif
    ihave Hkv := Hkv $$ HRD Hsw
    ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
    iapply HΦ
    iframe Htt Hkv Hfu HX HW
    iunfold queryRet
    iframe HeI
    isplitr
    · ipureintro; intro h; exact absurd h Hen
    isplitr
    · iunfold queryRespRo; iunfold adminRespRo; ileft; ipureintro; exact ⟨Hen, rfl⟩
    iunfold queryAns; ileft; iframe HeV; ipureintro; exact Hen

  irevert Hout
  simp only [auth.userGetOut, hcs]
  iintro ⟨%Herr, %v, Hrv, Hrs, %Huf⟩
  subst Herr
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrv
  iStructNamedPrefix Hrv "R"
  rw [Huf]
  wp_if_destruct
  · exact absurd rfl Hnn
  iapply wp_fupd
  wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  ihave Hkv := Hkv $$ HRD Hsw
  imod newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod adminResp_pbMsg etcdserverpb.AuthUserGetResponse resp _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ipersist RRoles
  ipersist Hrs
  ihave #Hro : EtcdPb.authUserGetRespRoC resp ⟨some hc, a0, []⟩ $$ []
  · iunfold EtcdPb.authUserGetRespRoC
    iunfold EtcdPb.authUserGetRespSubs
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexists h
      iexists _; iframe RHeader RRoles Hrs; simp only [EtcdPb.optHdr]; iexact Hhc
    iframe Hrpb; ipureintro; exact ufWire_nil _
  imodintro
  ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
  iapply HΦ
  iframe Htt Hkv Hfu HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, a0, []⟩
    isplitr
    rotate_left
    · ipureintro; rfl
    simp only [EtcdPb.pbAuthUserGetRespC_roC, EtcdPb.pbAuthUserListRespC_roC, EtcdPb.pbAuthRoleGetRespC_roC, EtcdPb.pbAuthRoleListRespC_roC, EtcdPb.pbAuthStatusRespC_roC]
    iexact Hro
  iunfold queryAns
  iright
  iexists sta, a0
  isplitr
  · ipureintro; exact ⟨rfl, Hl, hcs⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, a0, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.UserList.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserList.querySpec (GF := GF) (hG := hG) := by
  intro G BLq E Ch γa X W p r log hs hM
  wp_start as ⟨#Hb, #Hs, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  icases (authOwnFu_mode _ hs hM).1 $$ Hfu with ⟨Ho, Hfuel⟩
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendQueriesX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  iunfold storeQueriesX at Hst
  icases Hst with ⟨%ai, %Hai, #HQ⟩
  ihave #HQ := HQ $$ %B
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := isAuthQueriesX_read hM (.userList r) rfl hs $$ HQ
  isimp only [StoreRd.req, StoreRd.call, StoreRd.method, StoreRd.out] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW] as %v ⟨HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  subst hv
  wp_auto
  iunfold auth.userListOut at Hout
  icases Hout with ⟨%Herr, %v, %names, Hrv, Hrs, %Huf, %Hnm⟩
  subst Herr
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrv
  iStructNamedPrefix Hrv "R"
  rw [Huf]
  wp_if_destruct
  · exact absurd rfl Hnn
  iapply wp_fupd
  wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  ihave Hkv := Hkv $$ HRD Hsw
  imod newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod adminResp_pbMsg etcdserverpb.AuthUserListResponse resp _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ipersist RUsers
  ipersist Hrs
  ihave #Hro : EtcdPb.authUserListRespRoC resp ⟨some hc, names, []⟩ $$ []
  · iunfold EtcdPb.authUserListRespRoC
    iunfold EtcdPb.authUserListRespSubs
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexists h
      iexists _; iframe RHeader RUsers Hrs; simp only [EtcdPb.optHdr]; iexact Hhc
    iframe Hrpb; ipureintro; exact ufWire_nil _
  imodintro
  ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
  iapply HΦ
  iframe Htt Hkv Hfu HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, names, []⟩
    isplitr
    rotate_left
    · ipureintro; rfl
    simp only [EtcdPb.pbAuthUserGetRespC_roC, EtcdPb.pbAuthUserListRespC_roC, EtcdPb.pbAuthRoleGetRespC_roC, EtcdPb.pbAuthRoleListRespC_roC, EtcdPb.pbAuthStatusRespC_roC]
    iexact Hro
  iunfold queryAns
  iright
  iexists sta, names
  isplitr
  · ipureintro; exact ⟨rfl, Hl, Hnm⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, names, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.RoleGet.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleGet.querySpec (GF := GF) (hG := hG) := by
  intro G BLq E Ch γa X W p r role log hs hM
  wp_start as ⟨#Hb, #Hs, #Hr, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  icases (authOwnFu_mode _ hs hM).1 $$ Hfu with ⟨Ho, Hfuel⟩
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendQueriesX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  iunfold storeQueriesX at Hst
  icases Hst with ⟨%ai, %Hai, #HQ⟩
  ihave #HQ := HQ $$ %B
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := isAuthQueriesX_read hM (.roleGet r role) rfl hs $$ HQ
  isimp only [StoreRd.req, StoreRd.call, StoreRd.method, StoreRd.out] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW] as %v ⟨HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  · iexact Hr
  subst hv
  wp_auto
  have hcase : (sta.roles.lookup role) = none ∨ ∃ a, (sta.roles.lookup role) = some a := by
    cases (sta.roles.lookup role) <;> simp
  rcases hcase with hcs | ⟨a0, hcs⟩
  · -- absent: an error and no response
    irevert Hout
    simp only [auth.roleGetOut, hcs]
    iintro ⟨%Hr0, #He⟩
    subst Hr0
    icases authErrOf_ret _ err $$ [$Hpkg $He] with ⟨#HeI, #HeV, %Hen⟩
    wp_if_destruct
    rotate_left
    · exact absurd rfl Hif
    ihave Hkv := Hkv $$ HRD Hsw
    ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
    iapply HΦ
    iframe Htt Hkv Hfu HX HW
    iunfold queryRet
    iframe HeI
    isplitr
    · ipureintro; intro h; exact absurd h Hen
    isplitr
    · iunfold queryRespRo; iunfold adminRespRo; ileft; ipureintro; exact ⟨Hen, rfl⟩
    iunfold queryAns; ileft; iframe HeV; ipureintro; exact Hen

  irevert Hout
  simp only [auth.roleGetOut, hcs]
  iintro ⟨%Herr, %v, %pl, %ks, Hrv, %Huf, Hrs, %Hpm, #Hps⟩
  subst Herr
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrv
  iStructNamedPrefix Hrv "R"
  rw [Huf]
  wp_if_destruct
  · exact absurd rfl Hnn
  iapply wp_fupd
  wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  ihave Hkv := Hkv $$ HRD Hsw
  imod newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod adminResp_pbMsg etcdserverpb.AuthRoleGetResponse resp _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ipersist RPerm
  ipersist Hrs
  ihave #Hro : EtcdPb.authRoleGetRespRoC resp ⟨some hc, ks, []⟩ $$ []
  · iunfold EtcdPb.authRoleGetRespRoC
    iunfold EtcdPb.authRoleGetRespSubs
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexists h
      iexists _, pl; iframe RHeader RPerm Hrs Hps; simp only [EtcdPb.optHdr]; iexact Hhc
    iframe Hrpb; ipureintro; exact ufWire_nil _
  imodintro
  ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
  iapply HΦ
  iframe Htt Hkv Hfu HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, ks, []⟩
    isplitr
    rotate_left
    · ipureintro; rfl
    simp only [EtcdPb.pbAuthUserGetRespC_roC, EtcdPb.pbAuthUserListRespC_roC, EtcdPb.pbAuthRoleGetRespC_roC, EtcdPb.pbAuthRoleListRespC_roC, EtcdPb.pbAuthStatusRespC_roC]
    iexact Hro
  iunfold queryAns
  iright
  iexists sta, (ks.map (fun k => (⟨k.permType, k.key, k.rangeEnd⟩ : auth.PermW)))
  isplitr
  · ipureintro
    refine ⟨rfl, Hl, a0, hcs, ?_⟩
    by_cases h : role = auth.rootRole
    · rw [ite_eq_left h] at Hpm ⊢; rw [Hpm]; rfl
    · rw [ite_eq_right h] at Hpm ⊢; rw [Hpm, List.map_map]; rfl
  iunfold authQueryRespRo
  iexists ⟨some hc, ks, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.RoleList.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleList.querySpec (GF := GF) (hG := hG) := by
  intro G BLq E Ch γa X W p r log hs Pre Q Post hM hG
  wp_start as ⟨#Hb, #Hs, Htt, Hm, Hw1, Hw2, ⟨Hfu, HX⟩, HW⟩
  icases (authOwnFu_mode _ hs hM).1 $$ Hfu with ⟨Ho, Hfuel⟩
  icases mPreRest_split E log Pre Q Post hG $$ Hm with ⟨%cr, %B, HRD, Hsw, %hg, Hcs, Hkv⟩
  iunfold backendQueriesX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  iunfold storeQueriesX at Hst
  icases Hst with ⟨%ai, %Hai, #HQ⟩
  ihave #HQ := HQ $$ %B
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := isAuthQueriesX_locked hM hg (.roleList r) rfl hs Pre Q Post $$ HQ
  isimp only [StoreRd.req, StoreRd.call, StoreRd.method, StoreRd.out] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW $Hw1 $Hw2 $Hcs] as %v ⟨HPP, HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  subst hv
  wp_auto
  iunfold auth.roleListOut at Hout
  icases Hout with ⟨%Herr, %v, %names, Hrv, Hrs, %Huf, %Hnm⟩
  subst Herr
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrv
  iStructNamedPrefix Hrv "R"
  rw [Huf]
  wp_if_destruct
  · exact absurd rfl Hnn
  iapply wp_fupd
  wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  ihave Hkv := Hkv $$ HRD Hsw
  imod newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod adminResp_pbMsg etcdserverpb.AuthRoleListResponse resp _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ipersist RRoles
  ipersist Hrs
  ihave #Hro : EtcdPb.authRoleListRespRoC resp ⟨some hc, names, []⟩ $$ []
  · iunfold EtcdPb.authRoleListRespRoC
    iunfold EtcdPb.authRoleListRespSubs
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexists h
      iexists _; iframe RHeader RRoles Hrs; simp only [EtcdPb.optHdr]; iexact Hhc
    iframe Hrpb; ipureintro; exact ufWire_nil _
  imodintro
  ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
  iapply HΦ
  iframe Htt Hkv Hfu HX HW
  isplitl [HPP]
  · ileft; iexact HPP
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, names, []⟩
    isplitr
    rotate_left
    · ipureintro; rfl
    simp only [EtcdPb.pbAuthUserGetRespC_roC, EtcdPb.pbAuthUserListRespC_roC, EtcdPb.pbAuthRoleGetRespC_roC, EtcdPb.pbAuthRoleListRespC_roC, EtcdPb.pbAuthStatusRespC_roC]
    iexact Hro
  iunfold queryAns
  iright
  iexists sta, names
  isplitr
  · ipureintro; exact ⟨rfl, Hl, Hnm⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, names, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.AuthStatus.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.AuthStatus.querySpec (GF := GF) (hG := hG) := by
  intro G BLq E Ch γa X W p log hs hM
  wp_start as ⟨#Hb, #Hs, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  icases (authOwnFu_mode _ hs hM).1 $$ Hfu with ⟨Ho, Hfuel⟩
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendQueriesX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  iunfold storeQueriesX at Hst
  icases Hst with ⟨%ai, %Hai, #HQ⟩
  ihave #HQ := HQ $$ %B
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HEn := isAuthQueriesX_read hM (.isAuthEnabled) rfl hs $$ HQ
  isimp only [StoreRd.req, StoreRd.call, StoreRd.method, StoreRd.out] at HEn
  ihave #HRv := isAuthQueriesX_read hM (.revision) rfl hs $$ HQ
  isimp only [StoreRd.req, StoreRd.call, StoreRd.method, StoreRd.out] at HRv
  wp_apply HEn $$ [$HRD $Ho $HX $HW] as %v ⟨HRD, Ho, HX, HW, %sta, %Hl, %en, %hv⟩
  obtain ⟨hv, Hen⟩ := hv
  subst hv
  wp_auto
  wp_apply HRv $$ [$HRD $Ho $HX $HW] as %v ⟨HRD, Ho, HX, HW, %sta', %Hl', %rev, %hv⟩
  obtain ⟨hv, Hrv⟩ := hv
  subst hv
  wp_auto
  obtain rfl : sta = sta' := Option.some.inj (Hl.symm.trans Hl')
  iapply wp_fupd
  wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  ihave Hkv := Hkv $$ HRD Hsw
  irename «$r0» => Hrl
  generalize «$r0_ptr» = resp at *
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrl
  iStructNamedPrefix Hrl "R"
  imod newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod adminResp_pbMsg etcdserverpb.AuthStatusResponse resp _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ipersist REnabled
  ipersist RAuthRevision
  ihave #Hro : EtcdPb.authStatusRespRoC resp ⟨some hc, en, rev, []⟩ $$ []
  · iunfold EtcdPb.authStatusRespRoC
    iunfold EtcdPb.authStatusRespSubs
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexists h; iframe RHeader REnabled RAuthRevision; simp only [EtcdPb.optHdr]; iexact Hhc
    iframe Hrpb; ipureintro; exact ufWire_nil _
  imodintro
  ihave Hfu := (authOwnFu_mode _ hs hM).2 $$ [$Ho $Hfuel]
  iapply HΦ
  iframe Htt Hkv Hfu HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, en, rev, []⟩
    isplitr
    rotate_left
    · ipureintro; rfl
    simp only [EtcdPb.pbAuthUserGetRespC_roC, EtcdPb.pbAuthUserListRespC_roC, EtcdPb.pbAuthRoleGetRespC_roC, EtcdPb.pbAuthRoleListRespC_roC, EtcdPb.pbAuthStatusRespC_roC]
    iexact Hro
  iunfold queryAns
  iright
  iexists sta, (en, rev)
  isplitr
  · ipureintro; exact ⟨rfl, Hl, Hen, Hrv⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, en, rev, []⟩
  iframe Hro
  ipureintro; exact ⟨rfl, rfl⟩

end apply
end EtcdGrove
end Perennial

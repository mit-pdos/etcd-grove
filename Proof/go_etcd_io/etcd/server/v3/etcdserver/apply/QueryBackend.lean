/-
**The backend applier's auth queries** (`QuerySpecs.lean`; #102 item 5, 2026-12-22), over `newHeader` and the auth
store's reads (`isAuthQueriesX`): the reply completed with its header, and frozen.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QuerySpecs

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

/-- The reads among the auth store's steps. -/
theorem isAuthStepsX_queries (st : GoInterface) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb RD : IProp GF) (G : Prop) :
    isAuthStepsX st P f M X W Wb RD G ⊢ ∃ ai : GoInterfaceOk, ⌜st = GoInterface.ok ai⌝ ∗
      isAuthQueriesX ai P f M X W Wb RD G := by
  iintro H
  iunfold isAuthStepsX at H
  icases H with ⟨%ai, %h, -, -, -, -, -, -, -, -, -, -, -, -, #H⟩
  iexists ai; iframe H; ipureintro; exact h

/-- The KV resources taken apart for a read and `newHeader`: the auth reader's resource and the writer's half. -/
theorem kvOwn_split (E : AEnv GF) (log : mvcc.Log) :
    kvOwn E log ⊢ ∃ (cr : Int) (_ : mvcc.KBReal), E.RD ∗ srvApi.wStQ E.γs E.stq log cr ∗
      (E.RD -∗ srvApi.wStQ E.γs E.stq log cr -∗ kvOwn E log) := by
  iintro H
  iunfold kvOwn at H
  icases H with ⟨⟨%cr, Hsw⟩, Hbk, Hll, Hrd⟩
  iunfold kvBk at Hbk
  icases Hbk with ⟨%B, Hbk⟩
  iexists cr, B
  iframe Hrd Hsw
  iintro Hrd Hsw
  iunfold kvOwn
  iframe Hll Hrd
  isplitl [Hsw]
  · iexists cr; iexact Hsw
  iunfold kvBk; iexists B; iexact Hbk

/-- The critical section's resources taken apart for a read under the batch lock, and `newHeader`. -/
theorem mPreRest_split (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreRest E log Pre Q Post ⊢ ∃ (cr : Int) (B : mvcc.KBReal), E.RD ∗ srvApi.wStQ E.γs E.stq log cr ∗
      srvApi.csContractA (E.Pk B) E.f Pre Q Post ∗
      (E.RD -∗ srvApi.wStQ E.γs E.stq log cr -∗ kvOwn E log) := by
  iintro H
  iunfold mPreRest at H
  icases H with ⟨⟨%cr, Hsw⟩, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iexists cr, B
  iframe Hrd Hsw Hcs
  iintro Hrd Hsw
  iunfold kvOwn
  iframe Hll Hrd
  isplitl [Hsw]
  · iexists cr; iexact Hsw
  iunfold kvBk; iexists B; iframe Hbk Htk Hhk Htie

/-- A variable of the auth package's errors is an error the apply layer knows, and no `nil`. -/
theorem authErrOf_ret (e : auth.AuthErr) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ auth.authErrOf e err ⊢
      applyErrIs err ∗ ⌜err ≠ GoInterface.nil⌝ := by
  iintro ⟨#Hpkg, #He⟩
  isplitr
  · ihave #Hapk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    iapply authErrOf_applyErrIs e err $$ [Hapk He]
    iframe #
  iunfold auth.authErrOf at He
  icases He with ⟨%ei, -, %h⟩
  ipureintro; rw [h]; intro h'; cases h'

/-- **A refused principal's reply**, `&pb.AuthUserGetResponse{}` frozen. -/
theorem userGetResp_empty (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserGetResponse) ⊢ |={⊤}=> ⌜l ≠ null⌝ ∗
      ∃ c, (EtcdPb.pbAuthUserGetRespC (GF := GF)).data.roC l c := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamedPrefix Hl "R"
  imod adminResp_pbMsg etcdserverpb.AuthUserGetResponse l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hpb
  · iframe
  ipersist RHeader
  ipersist RRoles
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists ⟨none, [], []⟩
  rw [EtcdPb.pbAuthUserGetRespC_roC]
  iunfold EtcdPb.authUserGetRespRoC
  iunfold EtcdPb.authUserGetRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists null, slice.nil
    iframe RHeader RRoles
    isplitr
    · iapply ownSlice_nil
    simp only [EtcdPb.optHdr]; ipureintro; rfl
  iframe Hpb; ipureintro; exact ufWire_nil _

/-- **A refused principal's reply**, `&pb.AuthRoleGetResponse{}` frozen. -/
theorem roleGetResp_empty (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleGetResponse) ⊢ |={⊤}=> ⌜l ≠ null⌝ ∗
      ∃ c, (EtcdPb.pbAuthRoleGetRespC (GF := GF)).data.roC l c := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamedPrefix Hl "R"
  imod adminResp_pbMsg etcdserverpb.AuthRoleGetResponse l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hpb
  · iframe
  ipersist RHeader
  ipersist RPerm
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists ⟨none, [], []⟩
  rw [EtcdPb.pbAuthRoleGetRespC_roC]
  iunfold EtcdPb.authRoleGetRespRoC
  iunfold EtcdPb.authRoleGetRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists null, slice.nil, []
    iframe RHeader RPerm
    isplitr
    · iapply ownSlice_nil
    isplitr
    · simp only [EtcdPb.optHdr]; ipureintro; rfl
    iapply BigSepL2.bigSepL2_nil
  iframe Hpb; ipureintro; exact ufWire_nil _

theorem applierV3backend.UserGet.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserGet.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r name log hs hM hG
  wp_start as ⟨#Hb, #Hs, #Hr, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Ho, Hfuel⟩
  rw [← hM]
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendAuthStepsX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  icases isAuthStepsX_queries _ _ _ _ _ _ _ _ _ $$ Hst with ⟨%ai, %Hai, #HQ⟩
  iunfold isAuthQueriesX at HQ
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := HQ $$ %(.userGet r name) %hs %(iprop(True)) %(iprop(True)) %(iprop(True)) %(And.intro hG (And.intro ⟨γa, hM⟩ trivial))
  isimp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW] as %v ⟨-, HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  · iexact Hr
  subst hv
  have hcase : (sta.users.lookup name) = none ∨ ∃ a, (sta.users.lookup name) = some a := by
    cases (sta.users.lookup name) <;> simp
  rcases hcase with hcs | ⟨a0, hcs⟩
  · -- absent: an error and no response
    irevert Hout
    simp only [auth.userGetOut, hcs]
    iintro ⟨%Hr0, #He⟩
    subst Hr0
    icases authErrOf_ret _ err $$ [$Hpkg $He] with ⟨#HeI, %Hen⟩
    wp_auto
    ihave Hkv := Hkv $$ HRD Hsw
    iapply HΦ
    iframe Htt Hkv Ho Hfuel HX HW
    iunfold queryRet
    iframe HeI
    isplitr
    · ipureintro; intro h; exact absurd h Hen
    isplitr
    · iunfold queryRespRo; iunfold adminRespRo; ileft; ipureintro; exact ⟨Hen, rfl⟩
    iunfold queryAns; ileft; ipureintro; exact Hen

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
  iapply HΦ
  iframe Htt Hkv Ho Hfuel HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, a0, []⟩; iexact Hro
  iunfold queryAns
  iright
  iexists sta, a0
  isplitr
  · ipureintro; exact ⟨Hl, hcs⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, a0, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.UserList.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserList.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log hs hM hG
  wp_start as ⟨#Hb, #Hs, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Ho, Hfuel⟩
  rw [← hM]
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendAuthStepsX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  icases isAuthStepsX_queries _ _ _ _ _ _ _ _ _ $$ Hst with ⟨%ai, %Hai, #HQ⟩
  iunfold isAuthQueriesX at HQ
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := HQ $$ %(.userList r) %hs %(iprop(True)) %(iprop(True)) %(iprop(True)) %(And.intro hG (And.intro ⟨γa, hM⟩ trivial))
  isimp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW] as %v ⟨-, HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  subst hv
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
  iapply HΦ
  iframe Htt Hkv Ho Hfuel HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, names, []⟩; iexact Hro
  iunfold queryAns
  iright
  iexists sta, names
  isplitr
  · ipureintro; exact ⟨Hl, Hnm⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, names, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.RoleGet.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleGet.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r role log hs hM hG hsv
  wp_start as ⟨#Hb, #Hs, #Hr, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Ho, Hfuel⟩
  rw [← hM]
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendAuthStepsX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  icases isAuthStepsX_queries _ _ _ _ _ _ _ _ _ $$ Hst with ⟨%ai, %Hai, #HQ⟩
  iunfold isAuthQueriesX at HQ
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := HQ $$ %(.roleGet r role) %hs %(iprop(True)) %(iprop(True)) %(iprop(True)) %(And.intro hG (And.intro ⟨γa, hM⟩ hsv))
  isimp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW] as %v ⟨-, HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  · iexact Hr
  subst hv
  have hcase : (sta.roles.lookup role) = none ∨ ∃ a, (sta.roles.lookup role) = some a := by
    cases (sta.roles.lookup role) <;> simp
  rcases hcase with hcs | ⟨a0, hcs⟩
  · -- absent: an error and no response
    irevert Hout
    simp only [roleGetOutFz, hcs]
    iintro ⟨%Hr0, #He⟩
    subst Hr0
    icases authErrOf_ret _ err $$ [$Hpkg $He] with ⟨#HeI, %Hen⟩
    wp_auto
    ihave Hkv := Hkv $$ HRD Hsw
    iapply HΦ
    iframe Htt Hkv Ho Hfuel HX HW
    iunfold queryRet
    iframe HeI
    isplitr
    · ipureintro; intro h; exact absurd h Hen
    isplitr
    · iunfold queryRespRo; iunfold adminRespRo; ileft; ipureintro; exact ⟨Hen, rfl⟩
    iunfold queryAns; ileft; ipureintro; exact Hen

  irevert Hout
  simp only [roleGetOutFz, hcs]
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
  iapply HΦ
  iframe Htt Hkv Ho Hfuel HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, ks, []⟩; iexact Hro
  iunfold queryAns
  iright
  iexists sta, (ks.map (fun k => (⟨k.permType, k.key, k.rangeEnd⟩ : auth.PermW)))
  isplitr
  · ipureintro; exact ⟨Hl, ⟨a0, hcs, Hpm.imp id (fun h => by rw [h, List.map_map]; rfl)⟩⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, ks, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.RoleList.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleList.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log hs Pre Q Post hM hG
  wp_start as ⟨#Hb, #Hs, Htt, ⟨Hm, Hw1, Hw2⟩, ⟨Hfu, HX⟩, HW⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Ho, Hfuel⟩
  rw [← hM]
  icases mPreRest_split E log Pre Q Post $$ Hm with ⟨%cr, %B, HRD, Hsw, Hcs, Hkv⟩
  iunfold backendAuthStepsX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  icases isAuthStepsX_queries _ _ _ _ _ _ _ _ _ $$ Hst with ⟨%ai, %Hai, #HQ⟩
  iunfold isAuthQueriesX at HQ
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HRd := HQ $$ %(.roleList r) %hs %Pre %Q %Post %(And.intro hG (And.intro ⟨γa, hM⟩ trivial))
  isimp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte] at HRd
  wp_apply HRd $$ [$HRD $Ho $HX $HW $Hw1 $Hw2 $Hcs] as %v ⟨HPP, HRD, Ho, HX, HW, %sta, %Hl, %resp, %err, %hv, Hout⟩
  subst hv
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
  iapply HΦ
  iframe Htt Hkv Ho Hfuel HX HW
  isplitl [HPP]
  · ileft; iexact HPP
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, names, []⟩; iexact Hro
  iunfold queryAns
  iright
  iexists sta, names
  isplitr
  · ipureintro; exact ⟨Hl, Hnm⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, names, []⟩
  iframe Hro
  ipureintro; rfl

theorem applierV3backend.AuthStatus.wp_proofQuery (hHdr : applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.AuthStatus.querySpec (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p log hs hM hG
  wp_start as ⟨#Hb, #Hs, Htt, Hkv, ⟨Hfu, HX⟩, HW⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Ho, Hfuel⟩
  rw [← hM]
  icases kvOwn_split E log $$ Hkv with ⟨%cr, %B, HRD, Hsw, Hkv⟩
  iunfold backendAuthStepsX at Hs
  icases Hs with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  icases isAuthStepsX_queries _ _ _ _ _ _ _ _ _ $$ Hst with ⟨%ai, %Hai, #HQ⟩
  iunfold isAuthQueriesX at HQ
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  ihave #HEn := HQ $$ %(.isAuthEnabled) %hs %(iprop(True)) %(iprop(True)) %(iprop(True)) %(And.intro hG (And.intro ⟨γa, hM⟩ trivial))
  isimp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte] at HEn
  ihave #HRv := HQ $$ %(.revision) %hs %(iprop(True)) %(iprop(True)) %(iprop(True)) %(And.intro hG (And.intro ⟨γa, hM⟩ trivial))
  isimp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte] at HRv
  wp_apply HEn $$ [$HRD $Ho $HX $HW] as %v ⟨-, HRD, Ho, HX, HW, %sta, %Hl, %en, %hv⟩
  obtain ⟨hv, Hen⟩ := hv
  subst hv
  wp_apply HRv $$ [$HRD $Ho $HX $HW] as %v ⟨-, HRD, Ho, HX, HW, %sta', %Hl', %rev, %hv⟩
  obtain ⟨hv, Hrv⟩ := hv
  subst hv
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
  iapply HΦ
  iframe Htt Hkv Ho Hfuel HX HW
  iunfold queryRet
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hnn
  isplitr
  · iunfold queryRespRo; iunfold adminRespRo; iright; iexists ⟨some hc, en, rev, []⟩; iexact Hro
  iunfold queryAns
  iright
  iexists sta, (en, rev)
  isplitr
  · ipureintro; exact ⟨Hl, Hen, Hrv⟩
  iunfold authQueryRespRo
  iexists ⟨some hc, en, rev, []⟩
  iframe Hro
  ipureintro; exact ⟨rfl, rfl⟩

end apply
end EtcdGrove
end Perennial

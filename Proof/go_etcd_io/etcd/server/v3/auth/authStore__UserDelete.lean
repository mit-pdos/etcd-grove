/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserDelete
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Logger__Error
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- UserDelete uses the same locked operations with either kind of close. -/
theorem auth.authStore.UserDelete.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (name : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ userDeleteReqIs r name ∗ authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ tpAdmin st M ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (userDeleteF b0 name)) Close ∗
      ⌜∀ en : Bool, stepOk M hs (stepOf (userDeleteF en name))⌝ ∗
      capNextM M hs (stepOf (userDeleteF b0 name)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserDelete")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), tpAdmin st M ∗ (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthUserDeleteResponse resp err ∗ ∃ en : Bool, ⌜en = b0⌝ ∗ enabledVerdict M en ∗ adminOutP M hs (stepOf (userDeleteF en name)) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r name en sc0 be
  wp_start as ⟨#Hinv, #Hr, Hown, HWR, Hw1, Hw2, Htpa, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .userNotFound $$ Hpkg with ⟨%eUNF, #HeUNF⟩
  icases authErrVar_of_init .invalidAuthMgmt $$ Hpkg with ⟨%eIAM, #HeIAM⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, ⟨%tp0, -, -⟩, -, -⟩
  ihave Htpa := tpAdmin_F _ _ HMon $$ Htpa
  icases Htpa with ⟨%tp, %Atp, #Htp, #HtpokA, HA⟩
  ihave #Htpok := HtpokA
  iunfold tokenProviderOkA at Htpok
  icases Htpok with ⟨%tpi, %Htpi, -, -, -, #HInval, -, -⟩
  subst Htpi
  iunfold userDeleteReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN⟩
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hen, #Hev, Hca, #Hcsn⟩
  ihave Hen := flagAt_F _ _ _ HMon $$ Hen
  icases Hen with ⟨Hen, HenQ⟩
  iunfold adminBatchAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
  iunfold finishStep at Hfinish
  subst Hbi
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_join (Q := fun v => iprop(⌜v = #(decide (en = true ∧ name = go!"root"))⌝ ∗
      auth.aF go!"enabled" st ↦{DFrac.own (1 : Qp).half} en ∗ r_ptr ↦ r ∗ as_ptr ↦ st))
    at (if: _ then _ else #false) with [Hen r «as»] as ⟨%Hv, Hen, r, «as»⟩
  · cases en
    · (try wp_auto)
      iframe
      ipureintro; simp
    · (try wp_auto)
      iframe
      ipureintro; simp
  subst Hv
  wp_if_destruct
  · -- `root` with auth enabled: refused
    obtain ⟨Hen1, Hroot⟩ := Hif
    subst Hen1
    (try wp_auto)
    wp_apply h_String _ _ as %f1 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h_Error
    · iexact Hlgnn
    (try wp_auto)
    iapply HΦ
    iexists true, sc0

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    isplitl [Hpre]
    · iright; iframe Hpre; ipureintro; nofun
    isplitl [Hbe HT Hen HenQ Hca]
    · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iexists true
    isplitr
    · ipureintro; rfl
    iframe Hev
    iunfold adminOutP
    iright
    ihave %Hl := authOwn_exists_last M hs $$ Hown
    obtain ⟨st0, Hl⟩ := Hl
    iexists st0, (.err .invalidAuthMgmt)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      refine ⟨Hl, ?_⟩
      simp [stepOf, userDeleteF, rootRole, Hroot]
    simp only [outRes]
    iframe Hown
    simp only [authErrOf, AuthErr.var]; iexists eIAM; iframe HeIAM; ipureintro; rfl
  have hnr : ¬ (en = true ∧ name = rootRole) := Hif
  clear Hif
  wp_apply HBatch as %tx Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
  subst Hti
  iunfold adminCommit at Hcommit
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨#HRd, -, #HDelU, -, -, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %X
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨#HUG, -, -, -, -⟩
  wp_take_receipt as Hrc
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #name))
  iapply HUG $$ %st0 %name HL
  inext
  iintro %u ⟨HL, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · -- no such user
    ihave %Hnone := userOut_null st0 name $$ Hu
    have hout : (stepOf (userDeleteF en name)) st0 (.err .userNotFound) := by
      simp [stepOf, userDeleteF, hnr, Hnone]
    ihave Hclose := Hfinish $$ %st0 %(.err .userNotFound) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists en, sc0

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hen HenQ Hca]
    · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iexists en
    isplitr
    · ipureintro; rfl
    iframe Hev
    iunfold adminOutP
    iright
    iexists st0, (.err .userNotFound)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      exact ⟨Hl0, hout⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eUNF; iframe HeUNF; ipureintro; rfl
  ihave Hu' := userOut_some _ st0 name Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have Hstep := (stepOk_at (Hok en) st0 Hl0)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeDeleteUser" ti.v)) (Val #name))
  iapply HDelU $$ %st0 %X %name %AuthSess.init [$HL $Hrc $Hsw]
  · ipureintro; decide
  inext
  iintro ⟨HL, Hsw⟩
  (try wp_auto)
  have hstep : userDeleteF en name st0 = .next (bump (delUser st0 name)) := by
    simp [userDeleteF, hnr, Hur.1]
  obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
  have Hfit' := (Hfit _ _ rfl hstep).1
  ihave #Hcap1 := Hcap
  ihave #Hcn := capNextM_step M hs (userDeleteF en name) st0 (bump (delUser st0 name)) Hl0
    (by rw [hstep]; try simp_all) $$ Hcap1
  wp_apply Hcommit $$ %st %R %(delUser st0 name) %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
    as ⟨%rev, %Hrev, HL, Hown⟩
  · ipureintro
    refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_delUser _ _ (Hpk st0 Hl0 h1 h2), ?_⟩
    intro hM; exact absurd hM (by simp [HMon])
  have Hl1 := histLast_after M hs (delUser st0 name) rev (fun h => absurd h (by simp [HMon])) Hrev
  imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
  (try wp_auto)
  wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
    (Val #(GoInterface.ok ti)))
  icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
  iapply (h_refresh st R M ti (fun x => Lk x X) ({ delUser st0 name with revision := rev } : AuthState) (hs ++ [bump (delUser st0 name)]))
    $$ [HL Hca Hown]
  · iframe Hpkg Hinv
    isplitl [Hca]
    · iapply (cacheHalf_of_at _ _ _) $$ Hca Hcsn
    isplitr
    · iapply HRd
    isplitl [HL]
    · iExactEq HL
      all_goals rfl
    iframe Hsnap
    iframe Hown; ipureintro; exact ⟨permsFit_rev _ rev Hfit', fun _ h => by subst h; exact Hl1⟩
  inext
  iintro ⟨HL, Hca, Hown⟩
  icombine Hown HshR as Hown
  ihave Hown := (authOwnF_split _ _).2 $$ Hown
  (try wp_auto)
  wp_bind (App (Val #(methods tpi.ty go!"invalidateUser" tpi.v)) (Val #name))
  iapply HInval $$ %name [HA] [-]
  · iexact HA
  inext
  iintro HA
  iunfold ownUser at Hu
  icases Hu with ⟨%ums, %unm, %upw, %url, %uo, %usc, Hup, -, -, -, -⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hup
  icases typedPointsto_split _ _ _ $$ Hup with Hup
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hup
  (try wp_auto)
  wp_apply h_String _ _ as %f1 -
  (try wp_auto)
  wp_apply h_Strings _ _ as %f2 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply h_Info
  · iexact Hlgnn
  (try wp_auto)
  irename «$r0» => Hresp
  generalize «$r0_ptr» = resp at *
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hresp
  icases typedPointsto_split _ _ _ $$ Hresp with Hresp
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hresp
  (try wp_auto)
  ihave Hclose := Hfinish $$ %st0 %(.next (bump (delUser st0 name)))
    %({ (delUser st0 name) with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
  wp_apply HUnlock $$ %_ %(hs ++ [bump (delUser st0 name)]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
    as ⟨HPost, HT, Hown⟩
  · isplitl [HL]
    · iExactEq HL
      all_goals rfl
    ipureintro; exact Hl1
  (try wp_auto)
  iapply HΦ
  iexists en, ({ delUser st0 name with revision := rev } : AuthState)

  isplitl [HA]

  · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
  isplitl [HPost]
  · ileft; iexact HPost
  isplitl [Hbe HT Hen HenQ Hca]
  · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hsnap; iframe Hbe Hbeok
  isplitl [Header state sizeCache unknownFields]
  · iunfold respOk; isplitr
    · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
    · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
  iexists en
  isplitr
  · ipureintro; rfl
  iframe Hev
  iunfold adminOutP
  iright
  iexists st0, (.next (bump (delUser st0 name)))
  isplitr
  · ipureintro; exact tieStep_refresh M hs _ _ sc0 _ st0 Hl0 Hl1 rfl
  isplitr
  · ipureintro; exact ⟨Hl0, hstep.symm⟩
  simp only [outRes]
  isplitl [Hown]
  · iExactEq Hown
    all_goals rfl
  · ipureintro; trivial

theorem auth.authStore.UserDelete.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserDelete.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name en sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, Hown, HWR, Hw1, Hw2, Htpa, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (stepOf (userDeleteF en name)) en sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.UserDelete.wp_proofBatch h_refresh h_String h_Strings h_Error h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r name en sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $Htpa $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact Hok
  iintro !> %resp %err ⟨%b, %sc, Htpa, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe Htpa HPP Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.UserDelete.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserDelete.specT (GF := GF) (hG := hG) :=
  auth.authStore.UserDelete.specT_of_TB (auth.authStore.UserDelete.wp_tieB h_commitRevision h_refresh h_String h_Strings h_Error h_Info)

theorem auth.authStore.UserDelete.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserDelete.spec (GF := GF) (hG := hG) :=
  auth.authStore.UserDelete.spec_of_T (auth.authStore.UserDelete.wp_tie h_commitRevision h_refresh h_String h_Strings h_Error h_Info)

end proof

end EtcdGrove
end Perennial

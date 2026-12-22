/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__AuthEnable
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__setRevision
public import Spec.go_etcd_io.etcd.server.v3.auth.hasRootRole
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

/-- AuthEnable uses the same locked operations with either kind of close. -/
theorem auth.authStore.AuthEnable.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_setRevision : auth.authStore.setRevision.spec (GF := GF) (hG := hG))
    (h_hasRootRole : auth.hasRootRole.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ ⌜M.isOn = true⌝ ∗ authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ Wb ∗ tpAdmin st M ∗ forceCommitAt be T Wb ∗
      adminBatchAt be M T Wb Pre Start X Post Close false ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (authEnableF b0)) Close ∗
      ⌜∀ en : Bool, stepOk M hs (stepOf (authEnableF en))⌝ ∗
      capNextM M hs (stepOf (authEnableF b0)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"AuthEnable")) (Val #()))
  {{ (err : GoInterface), RET #err; ∃ (b : Bool) (sc : AuthState), tpAdmin st M ∗ authWRxU st M T b sc be ∗
      ∃ en : Bool, ⌜en = b0⌝ ∗ (Post ∨ (Pre ∗ ⌜en = true⌝)) ∗ enabledVerdict M en ∗ adminOutP M hs (stepOf (authEnableF en)) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post en sc0 be
  wp_start as ⟨#Hinv, %HisOn, Hown, HWR, Hw1, Hw2, Hw3, Htpa, Hforce, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  icases authErrVar_of_init .rootUserNotExist $$ Hpkg with ⟨%eRUN, #HeRUN⟩
  icases authErrVar_of_init .rootRoleNotExist $$ Hpkg with ⟨%eRRN, #HeRRN⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, ⟨%tp0, -, -⟩, #Hguard, -⟩
  ihave Htpa := tpAdmin_F _ _ HMon $$ Htpa
  icases Htpa with ⟨%tp, %Atp, #Htp, #HtpokA, HA⟩
  ihave #Htpok := HtpokA
  iunfold tokenProviderOkA at Htpok
  icases Htpok with ⟨%tpi, %Htpi, -, #HEnable, -, -, -, -⟩
  subst Htpi
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hen, #Hev, Hca, #Hcsn⟩
  ihave Hen := flagAt_F _ _ _ HMon $$ Hen
  icases Hen with ⟨Hen, HenQ⟩
  iunfold adminBatchAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
  iunfold finishStep at Hfinish
  subst Hbi
  iunfold forceCommitAt at Hforce
  ihave #HFC := Hforce $$ %bi %rfl
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hguard] as ⟨Hlk, HP⟩
  iunfold enabledP at HP
  rw [guardQ_ne_off M _ HMon]
  icases HP with ⟨%en', Hen', #Hev', Hg⟩
  icombine Hen Hen' gives %Heq
  subst Heq
  ihave Hen := (typedPointsto_half_split _ _ (1 : Qp)).2 $$ [Hen Hen']
  · iframe
  (try wp_auto)
  cases en
  rotate_left
  · -- enabled already: nothing
    (try wp_auto)
    wp_apply h_Info
    · iexact Hlgnn
    (try wp_auto)
    ihave ⟨Hen, Hen'⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ Hen
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
    · inext; iunfold enabledP; rw [guardQ_ne_off M _ HMon]; iexists true; iframe Hen' Hg; iexact Hev
    (try wp_auto)
    iapply HΦ
    iexists true, sc0

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    isplitl [Hbe HT Hen HenQ Hca]
    · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hcsn; iframe Hbe Hbeok
    iexists true
    isplitr
    · ipureintro; rfl
    isplitl [Hpre]
    · iright; iframe Hpre; ipureintro; rfl
    iframe Hev
    iunfold adminOutP
    iright
    ihave %Hl := authOwn_exists_last M hs $$ Hown
    obtain ⟨st0, Hl⟩ := Hl
    iexists st0, .same
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      refine ⟨Hl, ?_⟩
      simp [stepOf, authEnableF]
    simp only [outRes]
    iframe Hown
  (try wp_auto)
  wp_apply HBatch as %tx Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, -, #HUnlock⟩
  subst Hti
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨#HRd, -, -, -, -, #HSaveEn, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have Hstep := (stepOk_at (Hok false) st0 Hl0)
  ihave #HRd' := HRd $$ %X
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨#HUG, -, -, #HRR, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #(go!"root")))
  iapply HUG $$ %st0 %(go!"root") HL
  inext
  iintro %u ⟨HL, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · -- no root user
    ihave %Hnone := userOut_null st0 (go!"root") $$ Hu
    (try wp_auto)
    have hout : (stepOf (authEnableF false)) st0 (.err .rootUserNotExist) := by
      have : st0.users !! rootRole = none := Hnone
      simp [stepOf, authEnableF, this]
    ihave Hclose := Hfinish $$ %st0 %(.err .rootUserNotExist) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    wp_bind (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #()))
    iapply HFC $$ [$HT $Hw3]
    inext
    iintro HT
    (try wp_auto)
    ihave ⟨Hen, Hen'⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ Hen
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
    · inext; iunfold enabledP; rw [guardQ_ne_off M _ HMon]; iexists false; iframe Hen' Hg; iexact Hev
    (try wp_auto)
    iapply HΦ
    iexists false, sc0

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    isplitl [Hbe HT Hen HenQ Hca]
    · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hcsn; iframe Hbe Hbeok
    iexists false
    isplitr
    · ipureintro; rfl
    isplitl [HPost]
    · ileft; iexact HPost
    iframe Hev
    iunfold adminOutP
    iright
    iexists st0, (.err .rootUserNotExist)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      exact ⟨Hl0, hout⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eRUN; iframe HeRUN; ipureintro; rfl
  ihave Hu' := userOut_some _ st0 (go!"root") Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  wp_apply h_hasRootRole $$ [$Hu] as %root ⟨Hu, %Hroot⟩
  · ipureintro; rw [Hur.2.1]; exact Hur.2.2
  have hroot : st0.users !! rootRole = some roles := Hur.1
  cases root
  · -- the root user lacks the root role
    have hn : ¬ isRoot roles := by rw [← Hur.2.1]; exact of_decide_eq_false Hroot.symm
    simp only [Bool.not_false]
    (try wp_auto)
    have hout : (stepOf (authEnableF false)) st0 (.err .rootRoleNotExist) := by
      simp [stepOf, authEnableF, hroot, hn]
    ihave Hclose := Hfinish $$ %st0 %(.err .rootRoleNotExist) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    wp_bind (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #()))
    iapply HFC $$ [$HT $Hw3]
    inext
    iintro HT
    (try wp_auto)
    ihave ⟨Hen, Hen'⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ Hen
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
    · inext; iunfold enabledP; rw [guardQ_ne_off M _ HMon]; iexists false; iframe Hen' Hg; iexact Hev
    (try wp_auto)
    iapply HΦ
    iexists false, sc0

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    isplitl [Hbe HT Hen HenQ Hca]
    · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hcsn; iframe Hbe Hbeok
    iexists false
    isplitr
    · ipureintro; rfl
    isplitl [HPost]
    · ileft; iexact HPost
    iframe Hev
    iunfold adminOutP
    iright
    iexists st0, (.err .rootRoleNotExist)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      exact ⟨Hl0, hout⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eRRN; iframe HeRRN; ipureintro; rfl
  have hr : isRoot roles := by rw [← Hur.2.1]; exact of_decide_eq_true Hroot.symm
  have hstep : authEnableF false st0 = .next { st0 with enabled := true } := by
    simp [authEnableF, hroot, hr]
  have Hfit := (Hstep.2.1 _ _ rfl hstep).1
  simp only [Bool.not_true]
  wp_take_receipt as Hrc
  wp_bind (App (Val #(methods ti.ty go!"UnsafeSaveAuthEnabled" ti.v)) (Val #true))
  iapply HSaveEn $$ %st0 %X %true [$HL $Hrc]
  inext
  iintro HL
  (try wp_auto)
  wp_bind (App (Val #(methods tpi.ty go!"enable" tpi.v)) (Val #()))
  iapply HEnable $$ [HA] [-]
  · iexact HA
  inext
  iintro HA
  (try wp_auto)
  -- the new state appended (the revision unchanged), and recorded
  have hoff : M.isOn = false → ({ st0 with enabled := true } : AuthState).enabled = false := by
    intro h; exact absurd h (by simp [HMon])
  imod (authOwnF_append_same st R M hs st0 { st0 with enabled := true } Hl0 rfl
    (fun h1 h2 => permKeysOk_enabled _ _ (Hpk st0 Hl0 h1 h2)) hoff) $$ Hinv Hown [] with Hown
  · iapply (capNextM_step M hs (authEnableF false) st0 _ Hl0 hstep) $$ Hcap
  have Hl1 : histLast M (hs ++ [{ st0 with enabled := true }]) { st0 with enabled := true } := by
    cases M with
    | on γa => simp [histLast]
    | offN _ => cases HisOn
    | any => trivial
  imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
  ihave #Hev2 := enabledVerdict_of_snap M _ $$ Hsnap
  wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
    (Val #(GoInterface.ok ti)))
  icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
  iapply (h_refresh st R M ti (fun x => Lk x X) ({ st0 with enabled := true } : AuthState) (hs ++ [{ st0 with enabled := true }]))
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
    iframe Hown; ipureintro; exact ⟨Hfit, fun _ h => by subst h; exact Hl1⟩
  inext
  iintro ⟨HL, Hca, Hown⟩
  icombine Hown HshR as Hown
  ihave Hown := (authOwnF_split _ _).2 $$ Hown
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeReadAuthRevision" ti.v)) (Val #()))
  iapply HRR $$ %({ st0 with enabled := true } : AuthState) HL
  inext
  iintro %rv ⟨HL, %Hrv⟩
  (try wp_auto)
  icases (authOwnF_split M _).1 $$ Hown with ⟨Hown, Hsh⟩
  wp_apply (h_setRevision st R M rv (hs ++ [{ st0 with enabled := true }]) [] []
      { st0 with enabled := true }) $$ [$Hinv Hown] as ⟨Hown, -⟩
  · isplitl [Hown]
    · iapply (authOwnPM_nil M _).2
      iExactEq Hown
      all_goals simp
    simp only [List.isEmpty_nil, ↓reduceIte]
    isplitr
    · itrivial
    isplitr
    · iintro !> %x %hx; simp at hx
    ipureintro
    refine ⟨by simpa using Hl1, Hrv, by simp, by simp, by simp⟩
  ihave Hown := (authOwnF_split M _).2 $$ [Hown Hsh]
  · iframe Hsh
    iExactEq Hown
    all_goals simp
  (try wp_auto)
  wp_apply h_Info
  · iexact Hlgnn
  (try wp_auto)
  simp only [List.append_nil]
  ihave Hclose := Hfinish $$ %st0 %(.next { st0 with enabled := true })
    %({ st0 with enabled := true } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
  wp_apply HUnlock $$ %_ %(hs ++ [{ st0 with enabled := true }]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
    as ⟨HPost, HT, Hown⟩
  · isplitl [HL]
    · iExactEq HL
      all_goals rfl
    ipureintro; exact Hl1
  (try wp_auto)
  wp_bind (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #()))
  iapply HFC $$ [$HT $Hw3]
  inext
  iintro HT
  (try wp_auto)
  ihave ⟨Hen, Hen'⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ Hen
  -- (E3h) the field's ghost variable set to the new latest state's flag
  imod (enG_update st R M (hs ++ [{ st0 with enabled := true }]) false true
    (fun γa stl _ hl => by
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at hl
      subst hl; rfl)) $$ Hinv Hown Hg HenQ with ⟨Hown, Hg, HenQ⟩
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
  · inext; iunfold enabledP; rw [guardQ_ne_off M _ HMon]; iexists true; iframe Hen' Hg; iexact Hev2
  (try wp_auto)
  iapply HΦ
  iexists true, ({ st0 with enabled := true } : AuthState)

  isplitl [HA]

  · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
  isplitl [Hbe HT Hen HenQ Hca]
  · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev2 Hca Hsnap; iframe Hbe Hbeok
  iexists false
  isplitr
  · ipureintro; rfl
  isplitl [HPost]
  · ileft; iexact HPost
  iframe Hev
  iunfold adminOutP
  iright
  iexists st0, (.next { st0 with enabled := true })
  isplitr
  · ipureintro; exact tieStep_set M hs _ _ _ true _ _ Hl1 rfl (fun _ => rfl) rfl
  isplitr
  · ipureintro; exact ⟨Hl0, hstep.symm⟩
  simp only [outRes]
  isplitl [Hown]
  · iExactEq Hown
    all_goals rfl
  · ipureintro; trivial

theorem auth.authStore.AuthEnable.wp_tieB
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_setRevision : auth.authStore.setRevision.spec (GF := GF) (hG := hG))
    (h_hasRootRole : auth.hasRootRole.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.AuthEnable.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post en sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, %HisOn, Hown, HWR, Hw1, Hw2, Hw3, Htpa, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch false (by nofun) st be M P f T Wb Pre Q Post BL hs (stepOf (authEnableF en)) en sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, Hforce, Hback⟩
  iapply (auth.authStore.AuthEnable.wp_proofBatch h_refresh h_setRevision h_hasRootRole h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post en sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hown $HWR $Hw1 $Hw2 $Hw3 $Htpa $Hforce $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨HisOn, Hok⟩
  iintro !> %err ⟨%b, %sc, Htpa, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe Htpa Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.AuthEnable.wp_tie
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_setRevision : auth.authStore.setRevision.spec (GF := GF) (hG := hG))
    (h_hasRootRole : auth.hasRootRole.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.AuthEnable.specT (GF := GF) (hG := hG) :=
  auth.authStore.AuthEnable.specT_of_TB (auth.authStore.AuthEnable.wp_tieB h_refresh h_setRevision h_hasRootRole h_Info)

theorem auth.authStore.AuthEnable.wp_proof
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_setRevision : auth.authStore.setRevision.spec (GF := GF) (hG := hG))
    (h_hasRootRole : auth.hasRootRole.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.AuthEnable.spec (GF := GF) (hG := hG) :=
  auth.authStore.AuthEnable.spec_of_T (auth.authStore.AuthEnable.wp_tie h_refresh h_setRevision h_hasRootRole h_Info)

end proof

end EtcdGrove
end Perennial

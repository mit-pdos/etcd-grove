/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__AuthDisable
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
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

/-- AuthDisable uses the same locked operations with either kind of close. -/
theorem auth.authStore.AuthDisable.wp_proofBatch
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ Wb ∗ tpAdmin st M ∗ forceCommitAt be T Wb ∗
      adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (authDisableF b0)) Close ∗
      ⌜∀ en : Bool, stepOk M hs (stepOf (authDisableF en))⌝ ∗
      capNextM M hs (stepOf (authDisableF b0)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"AuthDisable")) (Val #()))
  {{ RET #(); ∃ (b : Bool) (sc : AuthState), tpAdmin st M ∗ authWRxU st M T b sc be ∗
      ∃ en : Bool, ⌜en = b0⌝ ∗ (Post ∨ (Pre ∗ ⌜en = false⌝)) ∗ enabledVerdict M en ∗ adminOutP M hs (stepOf (authDisableF en)) noExtra GoInterface.nil (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post en sc0 be
  wp_start as ⟨#Hinv, Hown, HWR, Hw1, Hw2, Hw3, Htpa, Hforce, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, ⟨%tp0, -, -⟩, #Hguard, -⟩
  ihave Htpa := tpAdmin_F _ _ HMon $$ Htpa
  icases Htpa with ⟨%tp, %Atp, #Htp, #HtpokA, HA⟩
  ihave #Htpok := HtpokA
  iunfold tokenProviderOkA at Htpok
  icases Htpok with ⟨%tpi, %Htpi, -, -, #HDisable, -, -, -⟩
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
  · -- disabled already: nothing
    (try wp_auto)
    ihave ⟨Hen, Hen'⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ Hen
    (try wp_auto)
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
      simp [stepOf, authDisableF]
    simp only [outRes]
    iframe Hown
  -- enabled: disable it
  simp only [Bool.not_true]
  (try wp_auto)
  wp_apply HBatch as %tx Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
  subst Hti
  iunfold adminCommit at Hcommit
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨-, -, -, -, -, #HSaveEn, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have Hstep := (stepOk_at (Hok true) st0 Hl0)
  wp_take_receipt as Hrc
  wp_bind (App (Val #(methods ti.ty go!"UnsafeSaveAuthEnabled" ti.v)) (Val #false))
  iapply HSaveEn $$ %st0 %X %false [$HL $Hrc]
  inext
  iintro HL
  (try wp_auto)
  have hstep : authDisableF true st0 = .next (bump { st0 with enabled := false }) := rfl
  obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
  have Hoff : M.isOn = false → M ≠ .any → ({ st0 with enabled := false } : AuthState).enabled = false :=
    fun _ _ => rfl
  ihave #Hcap1 := Hcap
  ihave #Hcn := capNextM_step M hs (authDisableF true) st0 (bump { st0 with enabled := false }) Hl0
    (by rw [hstep]; try simp_all) $$ Hcap1
  wp_apply Hcommit $$ %st %R %({ st0 with enabled := false } : AuthState) %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
    as ⟨%rev, %Hrev, HL, Hown⟩
  · ipureintro
    exact ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_enabled _ _ (Hpk st0 Hl0 h1 h2), Hoff⟩
  have Hl1 := histLast_after M hs { st0 with enabled := false } rev (fun _ => rfl) Hrev
  imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
  ihave #Hev2 := enabledVerdict_of_snap M _ $$ Hsnap
  (try wp_auto)
  ihave Hclose := Hfinish $$ %st0 %(.next (bump { st0 with enabled := false }))
    %({ st0 with enabled := false, revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
  wp_apply HUnlock $$ %_ %(hs ++ [bump { st0 with enabled := false }]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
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
  wp_bind (App (Val #(methods tpi.ty go!"disable" tpi.v)) (Val #()))
  iapply HDisable $$ [HA] [-]
  · iexact HA
  inext
  iintro HA
  (try wp_auto)
  wp_apply h_Info
  · iexact Hlgnn
  (try wp_auto)
  ihave ⟨Hen, Hen'⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ Hen
  -- (E3h) the field's ghost variable set to the new latest state's flag
  imod (enG_update st R M (hs ++ [bump { st0 with enabled := false }]) true false
    (fun γa stl _ hl => by
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at hl
      subst hl; rfl)) $$ Hinv Hown Hg HenQ with ⟨Hown, Hg, HenQ⟩
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
  · inext; iunfold enabledP; rw [guardQ_ne_off M _ HMon]; iexists false; iframe Hen' Hg; iexact Hev2
  (try wp_auto)
  iapply HΦ
  iexists false, sc0

  isplitl [HA]

  · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
  isplitl [Hbe HT Hen HenQ Hca]
  · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev2 Hca Hcsn; iframe Hbe Hbeok
  iexists true
  isplitr
  · ipureintro; rfl
  isplitl [HPost]
  · ileft; iexact HPost
  iframe Hev
  iunfold adminOutP
  iright
  iexists st0, (.next (bump { st0 with enabled := false }))
  isplitr
  · ipureintro; exact tieStep_setKeep M hs _ _ sc0 st0 false _ Hl0 Hl1 rfl (fun h => by cases h) rfl
  isplitr
  · ipureintro; exact ⟨Hl0, hstep.symm⟩
  simp only [outRes]
  isplitl [Hown]
  · iExactEq Hown
    all_goals rfl
  · ipureintro; trivial

theorem auth.authStore.AuthDisable.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.AuthDisable.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post en sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, Hown, HWR, Hw1, Hw2, Hw3, Htpa, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (stepOf (authDisableF en)) en sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, Hforce, Hback⟩
  iapply (auth.authStore.AuthDisable.wp_proofBatch h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post en sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hown $HWR $Hw1 $Hw2 $Hw3 $Htpa $Hforce $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact Hok
  iintro !> ⟨%b, %sc, Htpa, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe Htpa Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.AuthDisable.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.AuthDisable.specT (GF := GF) (hG := hG) :=
  auth.authStore.AuthDisable.specT_of_TB (auth.authStore.AuthDisable.wp_tieB h_commitRevision h_Info)

theorem auth.authStore.AuthDisable.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.AuthDisable.spec (GF := GF) (hG := hG) :=
  auth.authStore.AuthDisable.spec_of_T (auth.authStore.AuthDisable.wp_tie h_commitRevision h_Info)

end proof

end EtcdGrove
end Perennial

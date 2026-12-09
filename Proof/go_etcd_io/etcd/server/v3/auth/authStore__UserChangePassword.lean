/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserChangePassword
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__selectPassword
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_uber_org.zap.Strings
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

theorem auth.authStore.UserChangePassword.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserChangePassword.specT (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name pw hpw b0 sc0
  wp_start as ⟨#Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Htpa, Hcs, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .userNotFound $$ Hpkg with ⟨%eUNF, #HeUNF⟩
  icases authErrVar_of_init .noPasswordUser $$ Hpkg with ⟨%eNPU, #HeNPU⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, ⟨%tp0, -, -⟩, -, -⟩
  ihave ⟨Htpa, Hcla⟩ := tpAdmin_F _ _ HMon $$ Htpa
  icases Htpa with ⟨%tp, %Atp, #Htp, #HtpokA, HA⟩
  ihave #Htpok := HtpokA
  iunfold tokenProviderOkA at Htpok
  icases Htpok with ⟨%tpi, %Htpi, -, -, -, #HInval, -, -⟩
  subst Htpi
  iunfold userChangePasswordReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN, #Hpw, #Hhpw⟩
  iunfold authWRx at HWR
  icases HWR with ⟨⟨%be, Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  ihave #Hbeok' := Hbeok
  iunfold authWBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HBatch, #HFC, -⟩
  subst Hbi
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply HBatch as %tx Htx
  iunfold authBatchTxOk at Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLk⟩
  subst Hti
  ihave #HLk' := HLk
  iunfold authBatchTxLk at HLk'
  icases HLk' with ⟨#HLock, #HRd, #HPutU, -, -, -, -, -, #HUnlock, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs %Pre %Q %Post [$Hcs $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %Post
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨#HUG, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #name))
  iapply HUG $$ %st0 %name HL
  inext
  iintro %u ⟨HL, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · -- no such user
    ihave %Hnone := userOut_null st0 name $$ Hu
    wp_apply HUnlock $$ %st0 %Post %hs [$HL $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0

    isplitl [HA Hcla]

    · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRx; iframe HT Hfl Hev Hca Hcsn; iexists (GoInterface.ok bi); iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iunfold adminOutP
    iright
    iexists st0, (.err .userNotFound)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      refine ⟨Hl0, ?_⟩
      simp [stepOf, userChangePasswordF, Hnone]
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eUNF; iframe HeUNF; ipureintro; rfl
  ihave Hu' := userOut_someP _ st0 name Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  iunfold ownUser at Hu
  icases Hu with ⟨%ums, %unm, %upw, %url, %uo, %usc, Hup, #Hunm, #Hupw, #Hurl, #Huo⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hup
  icases typedPointsto_split _ _ _ $$ Hup with Hup
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hup
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have Hstep := (stepOk_at Hok st0 Hl0)
  (try wp_auto)
  wp_join (Q := fun v => iprop(⌜v = #(decide (ur.noPassword = false))⌝ ∗ user_ptr ↦ u ∗
      structFieldRef authpb.User go!"Options" u ↦ uo))
    at (if: _ then #true else _) with [user Options] as ⟨%Hv, user, Options⟩
  · wp_if_destruct
    · ihave #Huo0 := Huo
      iunfold userOptsIs at Huo0
      icases Huo0 with (%Hn | ⟨%Honn, -⟩)
      · iframe; ipureintro; simp [Hn.2.1]
      · exact absurd rfl Honn
    · iunfold userOptsIs at Huo
      icases Huo with (%Hn | ⟨%Honn, %ouf, %ou, -, #NoPassword, -, -, -⟩)
      · exact absurd Hn.1 Hif
      (try wp_auto)
      iframe
      ipureintro
      cases ur.noPassword <;> simp [Hif]
  subst Hv
  wp_if_destruct
  · -- the password selected
    (try wp_auto)
    ihave #Hbc := auth.authInv_bcryptCost _ _ _ $$ Hinv
    wp_apply (h_selectPassword st pw hpw) as %pwsl %e ⟨%pwb, #Hpwsl, %Hsel⟩
    · isplitr
      · ipureintro; exact Hst
      iexact Hbc
    (try wp_auto)
    cases e with
    | ok ei =>
      -- no password could be selected: `ErrNoPasswordUser`
      (try wp_auto)
      wp_apply HUnlock $$ %st0 %Post %hs [$HL $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
      · ipureintro; exact Hl0
      (try wp_auto)
      iapply HΦ
      iexists b0, sc0

      isplitl [HA Hcla]

      · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRx; iframe HT Hfl Hev Hca Hcsn; iexists (GoInterface.ok bi); iframe Hbe Hbeok
      isplitr
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
        · ileft; ipureintro; rfl
      iunfold adminOutP
      iright
      iexists st0, (.err .noPasswordUser)
      isplitr
      · ipureintro; exact tieStep_same _ _ _ _
      isplitr
      · ipureintro
        refine ⟨Hl0, ?_⟩
        have hok : ¬ selectPwOk pw hpw := fun h => by cases Hsel.2 h
        have hnp : st0.noPw name = false := by rw [← Hur.2.2.2]; simpa using Hif
        simp [stepOf, userChangePasswordF, Hur.1, hnp, hok]
      simp only [outRes, authErrOf, AuthErr.var]
      iframe Hown
      iexists eNPU; iframe HeNPU; ipureintro; rfl
    | nil =>
      (try wp_auto)
      wp_apply +noauto wp_string_to_bytes as %nsl ⟨Hnsl, -⟩
      ipersist Hnsl
      wp_take_receipt as Hrc
      let urN : UserRec := ⟨name, pwb, ur.roles, ur.noPassword, ur.optsUF, ur.optsOk, ur.npOk⟩
      ihave Hnu : ownUser «$r0_ptr» urN $$ [«$r0»]
      · iunfold ownUser
        iexists _, _, _, _, _, _
        iframe «$r0»
        isplitr
        · iexact Hnsl
        isplitr
        · iexact Hpwsl
        isplitr
        · iexact Hurl
        · iexact Huo
      wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #«$r0_ptr»))
      iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init [$HL $Hrc $Hsw $Hnu]
      · ipureintro; exact ⟨by decide, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
      inext
      iintro ⟨HL, Hsw, -⟩
      have hput : putUserRec st0 urN = st0 := by
        rw [putUserRec_same st0 urN Hur.2.2.2]
        simp only [urN, putUser, Hur.2.1]
        cases st0
        simp only [AuthState.mk.injEq, _root_.and_true, _root_.true_and]
        exact GMap.insert_id _ _ _ Hur.1
      rw [hput]
      (try wp_auto)
      have hstep : userChangePasswordF name (selectPwOk pw hpw) st0 = .next (bump st0) := by
        simp [userChangePasswordF, Hur.1, Hsel.1 rfl]
      obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
      have Hfit' := (Hfit _ _ rfl hstep).1
      ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw)) st0 (bump st0) Hl0
        (by rw [hstep]; try simp_all) $$ Hcap
      wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw st0 Post hs st0)
        $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
      · ipureintro
        refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
        intro hM; exact absurd hM (by simp [HMon])
      have Hl1 := histLast_after M hs st0 rev (fun h => absurd h (by simp [HMon])) Hrev
      imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
      (try wp_auto)
      wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
        (Val #(GoInterface.ok ti)))
      icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
      iapply (h_refresh st R M ti (fun x => Lk x Post) ({ st0 with revision := rev } : AuthState) (hs ++ [bump st0]))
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
      wp_apply HUnlock $$ %_ %Post %(hs ++ [bump st0]) [HL $Hsw $Hown $Hw1 $Hw2]
        as ⟨HPost, HT, Hown⟩
      · isplitl [HL]
        · iExactEq HL
          all_goals rfl
        ipureintro; exact Hl1
      (try wp_auto)
      iapply HΦ
      iexists b0, ({ st0 with revision := rev } : AuthState)

      isplitl [HA Hcla]

      · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRx; iframe HT Hfl Hev Hca Hsnap; iexists (GoInterface.ok bi); iframe Hbe Hbeok
      isplitl [Header state sizeCache unknownFields]
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
        · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
      iunfold adminOutP
      iright
      iexists st0, (.next (bump st0))
      isplitr
      · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
      isplitr
      · ipureintro; exact ⟨Hl0, hstep.symm⟩
      simp only [outRes]
      iframe Hown
  · -- a no-password user: no password
    (try wp_auto)
    wp_apply +noauto wp_string_to_bytes as %nsl ⟨Hnsl, -⟩
    ipersist Hnsl
    wp_take_receipt as Hrc
    let urN : UserRec := ⟨name, [], ur.roles, ur.noPassword, ur.optsUF, ur.optsOk, ur.npOk⟩
    ihave Hnu : ownUser «$r0_ptr» urN $$ [«$r0»]
    · iunfold ownUser
      iexists _, _, _, _, _, _
      iframe «$r0»
      isplitr
      · iexact Hnsl
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iexact Hurl
      · iexact Huo
    wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #«$r0_ptr»))
    iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init [$HL $Hrc $Hsw $Hnu]
    · ipureintro; exact ⟨by decide, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
    inext
    iintro ⟨HL, Hsw, -⟩
    have hput : putUserRec st0 urN = st0 := by
      rw [putUserRec_same st0 urN Hur.2.2.2]
      simp only [urN, putUser, Hur.2.1]
      cases st0
      simp only [AuthState.mk.injEq, _root_.and_true, _root_.true_and]
      exact GMap.insert_id _ _ _ Hur.1
    rw [hput]
    (try wp_auto)
    have hnp : st0.noPw name = true := by rw [← Hur.2.2.2]; simpa using Hif
    have hstep : userChangePasswordF name (selectPwOk pw hpw) st0 = .next (bump st0) := by
      simp [userChangePasswordF, Hur.1, hnp]
    obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
    have Hfit' := (Hfit _ _ rfl hstep).1
    ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw)) st0 (bump st0) Hl0
      (by rw [hstep]; try simp_all) $$ Hcap
    wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw st0 Post hs st0)
      $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
    · ipureintro
      refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
      intro hM; exact absurd hM (by simp [HMon])
    have Hl1 := histLast_after M hs st0 rev (fun h => absurd h (by simp [HMon])) Hrev
    imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
    (try wp_auto)
    wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
      (Val #(GoInterface.ok ti)))
    icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
    iapply (h_refresh st R M ti (fun x => Lk x Post) ({ st0 with revision := rev } : AuthState) (hs ++ [bump st0]))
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
    wp_apply HUnlock $$ %_ %Post %(hs ++ [bump st0]) [HL $Hsw $Hown $Hw1 $Hw2]
      as ⟨HPost, HT, Hown⟩
    · isplitl [HL]
      · iExactEq HL
        all_goals rfl
      ipureintro; exact Hl1
    (try wp_auto)
    iapply HΦ
    iexists b0, ({ st0 with revision := rev } : AuthState)

    isplitl [HA Hcla]

    · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRx; iframe HT Hfl Hev Hca Hsnap; iexists (GoInterface.ok bi); iframe Hbe Hbeok
    isplitl [Header state sizeCache unknownFields]
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
      · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
    iunfold adminOutP
    iright
    iexists st0, (.next (bump st0))
    isplitr
    · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
    isplitr
    · ipureintro; exact ⟨Hl0, hstep.symm⟩
    simp only [outRes]
    iframe Hown


theorem auth.authStore.UserChangePassword.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserChangePassword.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name pw hpw b0 sc0 be
  wp_start as ⟨#Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Htpa, Hcs, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .userNotFound $$ Hpkg with ⟨%eUNF, #HeUNF⟩
  icases authErrVar_of_init .noPasswordUser $$ Hpkg with ⟨%eNPU, #HeNPU⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, ⟨%tp0, -, -⟩, -, -⟩
  ihave ⟨Htpa, Hcla⟩ := tpAdmin_F _ _ HMon $$ Htpa
  icases Htpa with ⟨%tp, %Atp, #Htp, #HtpokA, HA⟩
  ihave #Htpok := HtpokA
  iunfold tokenProviderOkA at Htpok
  icases Htpok with ⟨%tpi, %Htpi, -, -, -, #HInval, -, -⟩
  subst Htpi
  iunfold userChangePasswordReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN, #Hpw, #Hhpw⟩
  iunfold authWRxB at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  ihave #Hbeok' := Hbeok
  iunfold authWBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HBatch, #HFC, -⟩
  subst Hbi
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply HBatch as %tx Htx
  iunfold authBatchTxOk at Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLk⟩
  subst Hti
  ihave #HLk' := HLk
  iunfold authBatchTxLk at HLk'
  icases HLk' with ⟨#HLock, #HRd, #HPutU, -, -, -, -, -, #HUnlock, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs %Pre %Q %Post [$Hcs $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %Post
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨#HUG, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #name))
  iapply HUG $$ %st0 %name HL
  inext
  iintro %u ⟨HL, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · -- no such user
    ihave %Hnone := userOut_null st0 name $$ Hu
    wp_apply HUnlock $$ %st0 %Post %hs [$HL $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0

    isplitl [HA Hcla]

    · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxB; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iunfold adminOutP
    iright
    iexists st0, (.err .userNotFound)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      refine ⟨Hl0, ?_⟩
      simp [stepOf, userChangePasswordF, Hnone]
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eUNF; iframe HeUNF; ipureintro; rfl
  ihave Hu' := userOut_someP _ st0 name Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  iunfold ownUser at Hu
  icases Hu with ⟨%ums, %unm, %upw, %url, %uo, %usc, Hup, #Hunm, #Hupw, #Hurl, #Huo⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hup
  icases typedPointsto_split _ _ _ $$ Hup with Hup
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hup
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have Hstep := (stepOk_at Hok st0 Hl0)
  (try wp_auto)
  wp_join (Q := fun v => iprop(⌜v = #(decide (ur.noPassword = false))⌝ ∗ user_ptr ↦ u ∗
      structFieldRef authpb.User go!"Options" u ↦ uo))
    at (if: _ then #true else _) with [user Options] as ⟨%Hv, user, Options⟩
  · wp_if_destruct
    · ihave #Huo0 := Huo
      iunfold userOptsIs at Huo0
      icases Huo0 with (%Hn | ⟨%Honn, -⟩)
      · iframe; ipureintro; simp [Hn.2.1]
      · exact absurd rfl Honn
    · iunfold userOptsIs at Huo
      icases Huo with (%Hn | ⟨%Honn, %ouf, %ou, -, #NoPassword, -, -, -⟩)
      · exact absurd Hn.1 Hif
      (try wp_auto)
      iframe
      ipureintro
      cases ur.noPassword <;> simp [Hif]
  subst Hv
  wp_if_destruct
  · -- the password selected
    (try wp_auto)
    ihave #Hbc := auth.authInv_bcryptCost _ _ _ $$ Hinv
    wp_apply (h_selectPassword st pw hpw) as %pwsl %e ⟨%pwb, #Hpwsl, %Hsel⟩
    · isplitr
      · ipureintro; exact Hst
      iexact Hbc
    (try wp_auto)
    cases e with
    | ok ei =>
      -- no password could be selected: `ErrNoPasswordUser`, the step's
      (try wp_auto)
      wp_apply HUnlock $$ %st0 %Post %hs [$HL $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
      · ipureintro; exact Hl0
      (try wp_auto)
      iapply HΦ
      iexists b0, sc0

      isplitl [HA Hcla]

      · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRxB; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
      isplitr
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
        · ileft; ipureintro; rfl
      iunfold adminOutP
      iright
      iexists st0, (.err .noPasswordUser)
      isplitr
      · ipureintro; exact tieStep_same _ _ _ _
      isplitr
      · ipureintro
        refine ⟨Hl0, ?_⟩
        have hok : ¬ selectPwOk pw hpw := fun h => by cases Hsel.2 h
        have hnp : st0.noPw name = false := by rw [← Hur.2.2.2]; simpa using Hif
        simp [stepOf, userChangePasswordF, Hur.1, hnp, hok]
      simp only [outRes, authErrOf, AuthErr.var]
      iframe Hown
      iexists eNPU; iframe HeNPU; ipureintro; rfl
    | nil =>
      (try wp_auto)
      wp_apply +noauto wp_string_to_bytes as %nsl ⟨Hnsl, -⟩
      ipersist Hnsl
      wp_take_receipt as Hrc
      let urN : UserRec := ⟨name, pwb, ur.roles, ur.noPassword, ur.optsUF, ur.optsOk, ur.npOk⟩
      ihave Hnu : ownUser «$r0_ptr» urN $$ [«$r0»]
      · iunfold ownUser
        iexists _, _, _, _, _, _
        iframe «$r0»
        isplitr
        · iexact Hnsl
        isplitr
        · iexact Hpwsl
        isplitr
        · iexact Hurl
        · iexact Huo
      wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #«$r0_ptr»))
      iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init [$HL $Hrc $Hsw $Hnu]
      · ipureintro; exact ⟨by decide, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
      inext
      iintro ⟨HL, Hsw, -⟩
      have hput : putUserRec st0 urN = st0 := by
        rw [putUserRec_same st0 urN Hur.2.2.2]
        simp only [urN, putUser, Hur.2.1]
        cases st0
        simp only [AuthState.mk.injEq, _root_.and_true, _root_.true_and]
        exact GMap.insert_id _ _ _ Hur.1
      rw [hput]
      (try wp_auto)
      have hstep : userChangePasswordF name (selectPwOk pw hpw) st0 = .next (bump st0) := by
        simp [userChangePasswordF, Hur.1, Hsel.1 rfl]
      obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
      have Hfit' := (Hfit _ _ rfl hstep).1
      ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw)) st0 (bump st0) Hl0
        (by rw [hstep]; try simp_all) $$ Hcap
      wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw st0 Post hs st0)
        $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
      · ipureintro
        refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
        intro hM; exact absurd hM (by simp [HMon])
      have Hl1 := histLast_after M hs st0 rev (fun h => absurd h (by simp [HMon])) Hrev
      imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
      (try wp_auto)
      wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
        (Val #(GoInterface.ok ti)))
      icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
      iapply (h_refresh st R M ti (fun x => Lk x Post) ({ st0 with revision := rev } : AuthState) (hs ++ [bump st0]))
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
      wp_apply HUnlock $$ %_ %Post %(hs ++ [bump st0]) [HL $Hsw $Hown $Hw1 $Hw2]
        as ⟨HPost, HT, Hown⟩
      · isplitl [HL]
        · iExactEq HL
          all_goals rfl
        ipureintro; exact Hl1
      (try wp_auto)
      iapply HΦ
      iexists b0, ({ st0 with revision := rev } : AuthState)

      isplitl [HA Hcla]

      · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRxB; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
      isplitl [Header state sizeCache unknownFields]
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
        · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
      iunfold adminOutP
      iright
      iexists st0, (.next (bump st0))
      isplitr
      · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
      isplitr
      · ipureintro; exact ⟨Hl0, hstep.symm⟩
      simp only [outRes]
      iframe Hown
  · -- a no-password user: no password
    (try wp_auto)
    wp_apply +noauto wp_string_to_bytes as %nsl ⟨Hnsl, -⟩
    ipersist Hnsl
    wp_take_receipt as Hrc
    let urN : UserRec := ⟨name, [], ur.roles, ur.noPassword, ur.optsUF, ur.optsOk, ur.npOk⟩
    ihave Hnu : ownUser «$r0_ptr» urN $$ [«$r0»]
    · iunfold ownUser
      iexists _, _, _, _, _, _
      iframe «$r0»
      isplitr
      · iexact Hnsl
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iexact Hurl
      · iexact Huo
    wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #«$r0_ptr»))
    iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init [$HL $Hrc $Hsw $Hnu]
    · ipureintro; exact ⟨by decide, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
    inext
    iintro ⟨HL, Hsw, -⟩
    have hput : putUserRec st0 urN = st0 := by
      rw [putUserRec_same st0 urN Hur.2.2.2]
      simp only [urN, putUser, Hur.2.1]
      cases st0
      simp only [AuthState.mk.injEq, _root_.and_true, _root_.true_and]
      exact GMap.insert_id _ _ _ Hur.1
    rw [hput]
    (try wp_auto)
    have hnp : st0.noPw name = true := by rw [← Hur.2.2.2]; simpa using Hif
    have hstep : userChangePasswordF name (selectPwOk pw hpw) st0 = .next (bump st0) := by
      simp [userChangePasswordF, Hur.1, hnp]
    obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
    have Hfit' := (Hfit _ _ rfl hstep).1
    ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw)) st0 (bump st0) Hl0
      (by rw [hstep]; try simp_all) $$ Hcap
    wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw st0 Post hs st0)
      $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
    · ipureintro
      refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
      intro hM; exact absurd hM (by simp [HMon])
    have Hl1 := histLast_after M hs st0 rev (fun h => absurd h (by simp [HMon])) Hrev
    imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
    (try wp_auto)
    wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
      (Val #(GoInterface.ok ti)))
    icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
    iapply (h_refresh st R M ti (fun x => Lk x Post) ({ st0 with revision := rev } : AuthState) (hs ++ [bump st0]))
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
    wp_apply HUnlock $$ %_ %Post %(hs ++ [bump st0]) [HL $Hsw $Hown $Hw1 $Hw2]
      as ⟨HPost, HT, Hown⟩
    · isplitl [HL]
      · iExactEq HL
        all_goals rfl
      ipureintro; exact Hl1
    (try wp_auto)
    iapply HΦ
    iexists b0, ({ st0 with revision := rev } : AuthState)

    isplitl [HA Hcla]

    · rw [tpAdmin_ne_off _ _ HMon]; isplitr [Hcla] <;> first | iexact Hcla | (iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #)
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxB; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
    isplitl [Header state sizeCache unknownFields]
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
      · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
    iunfold adminOutP
    iright
    iexists st0, (.next (bump st0))
    isplitr
    · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
    isplitr
    · ipureintro; exact ⟨Hl0, hstep.symm⟩
    simp only [outRes]
    iframe Hown


theorem auth.authStore.UserChangePassword.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserChangePassword.spec (GF := GF) (hG := hG) :=
  auth.authStore.UserChangePassword.spec_of_T (auth.authStore.UserChangePassword.wp_tie h_commitRevision h_refresh h_selectPassword h_String h_Strings h_Info)

end proof

end EtcdGrove
end Perennial

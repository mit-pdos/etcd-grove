/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.RecSize
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserChangePassword
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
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

theorem auth.authStore.UserChangePassword.wp_proofTie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserChangePassword.specT (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name pw hpw b0 sc0 BL
  wp_start as ⟨#Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Htpa, Hcs, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .userNotFound $$ Hpkg with ⟨%eUNF, #HeUNF⟩
  icases authErrVar_of_init .noPasswordUser $$ Hpkg with ⟨%eNPU, #HeNPU⟩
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
  iunfold userChangePasswordReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN, #Hpw, #Hhpw, %Hhle⟩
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

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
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
    wp_apply (h_selectPassword st pw hpw) as %pwsl %e ⟨%pwb, #Hpwsl, %Hsel, %Hpwb, %Hpwle⟩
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

      isplitl [HA]

      · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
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
        have hnp : st0.noPw name = false := by rw [← Hur.2.2.2.1]; simpa using Hif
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
      iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init %(selectPwBytes pw hpw) [$HL $Hrc $Hsw $Hnu]
      · ipureintro; exact ⟨trivial, by decide, Hpwb, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          userEncode_lt_pw ur urN Hur.2.2.2.2.2 (by
              have := Hlen st0 Hl0 name (by rw [Hur.1]; rfl)
              show name.length ≤ _; unfold backend.maxKeySize at this; omega)
            (by have := Hpwle rfl; show pwb.length ≤ _; unfold reqFieldMax at Hhle; omega) rfl rfl,
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
      inext
      iintro ⟨HL, Hsw, -⟩
      let st1 : AuthState := changePw st0 name (selectPwBytes pw hpw)
      have hput : putUserRec st0 urN (selectPwBytes pw hpw) = st1 :=
        putUserRec_changePw st0 urN _ (by rw [Hur.1, ← Hur.2.1]) Hur.2.2.2.1
      rw [hput]
      (try wp_auto)
      have hnp : st0.noPw name = false := by rw [← Hur.2.2.2.1]; simpa using Hif
      have hstep : userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw) st0 = .next (bump st1) := by
        simp [userChangePasswordF, Hur.1, hnp, Hsel.1 rfl, st1]
      obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
      have Hfit' := (Hfit _ _ rfl hstep).1
      ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw)) st0 (bump st1) Hl0
        (by rw [hstep]; try simp_all) $$ Hcap
      wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw st1 Post hs st0 BL (fun _ _ => iprop(True)))
        $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
      · isplitr
        · iapply saveRevRb_true
        ipureintro
        refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
        intro hM; exact absurd hM (by simp [HMon])
      have Hl1 := histLast_after M hs st1 rev (fun h => absurd h (by simp [HMon])) Hrev
      imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
      (try wp_auto)
      wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
        (Val #(GoInterface.ok ti)))
      icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
      iapply (h_refresh st R M ti (fun x => Lk x Post) ({ st1 with revision := rev } : AuthState) (hs ++ [bump st1]))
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
      wp_apply HUnlock $$ %_ %Post %(hs ++ [bump st1]) [HL $Hsw $Hown $Hw1 $Hw2]
        as ⟨HPost, HT, Hown⟩
      · isplitl [HL]
        · iExactEq HL
          all_goals rfl
        ipureintro; exact Hl1
      (try wp_auto)
      iapply HΦ
      iexists b0, ({ st1 with revision := rev } : AuthState)

      isplitl [HA]

      · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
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
      iexists st0, (.next (bump st1))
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
    iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init %(none : Option (List w8)) [$HL $Hrc $Hsw $Hnu]
    · ipureintro; exact ⟨trivial, by decide, pwKnown_none _, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          userEncode_lt_pw ur urN Hur.2.2.2.2.2 (by
              have := Hlen st0 Hl0 name (by rw [Hur.1]; rfl)
              show name.length ≤ _; unfold backend.maxKeySize at this; omega)
            (by simp [urN]) rfl rfl,
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
    inext
    iintro ⟨HL, Hsw, -⟩
    let st1 : AuthState := changePw st0 name (none : Option (List w8))
    have hput : putUserRec st0 urN (none : Option (List w8)) = st1 :=
      putUserRec_changePw st0 urN _ (by rw [Hur.1, ← Hur.2.1]) Hur.2.2.2.1
    rw [hput]
    (try wp_auto)
    have hnp : st0.noPw name = true := by rw [← Hur.2.2.2.1]; simpa using Hif
    have hstep : userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw) st0 = .next (bump st1) := by
      simp [userChangePasswordF, Hur.1, hnp, st1]
    obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
    have Hfit' := (Hfit _ _ rfl hstep).1
    ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw)) st0 (bump st1) Hl0
      (by rw [hstep]; try simp_all) $$ Hcap
    wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw st1 Post hs st0 BL (fun _ _ => iprop(True)))
      $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
    · isplitr
      · iapply saveRevRb_true
      ipureintro
      refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
      intro hM; exact absurd hM (by simp [HMon])
    have Hl1 := histLast_after M hs st1 rev (fun h => absurd h (by simp [HMon])) Hrev
    imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
    (try wp_auto)
    wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
      (Val #(GoInterface.ok ti)))
    icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
    iapply (h_refresh st R M ti (fun x => Lk x Post) ({ st1 with revision := rev } : AuthState) (hs ++ [bump st1]))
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
    wp_apply HUnlock $$ %_ %Post %(hs ++ [bump st1]) [HL $Hsw $Hown $Hw1 $Hw2]
      as ⟨HPost, HT, Hown⟩
    · isplitl [HL]
      · iExactEq HL
        all_goals rfl
      ipureintro; exact Hl1
    (try wp_auto)
    iapply HΦ
    iexists b0, ({ st1 with revision := rev } : AuthState)

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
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
    iexists st0, (.next (bump st1))
    isplitr
    · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
    isplitr
    · ipureintro; exact ⟨Hl0, hstep.symm⟩
    simp only [outRes]
    iframe Hown


/-- UserChangePassword uses the same locked operations with either kind of close. -/
theorem auth.authStore.UserChangePassword.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (name pw hpw : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ userChangePasswordReqIs r name pw hpw ∗ ⌜userKeysOk M hs⌝ ∗ authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ tpAdmin st M ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) Close ∗
      ⌜stepOk M hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw)))⌝ ∗ capNextM M hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserChangePassword")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), tpAdmin st M ∗ (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthUserChangePasswordResponse resp err ∗ adminOutP M hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r name pw hpw b0 sc0 be
  wp_start as ⟨#Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Htpa, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .userNotFound $$ Hpkg with ⟨%eUNF, #HeUNF⟩
  icases authErrVar_of_init .noPasswordUser $$ Hpkg with ⟨%eNPU, #HeNPU⟩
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
  iunfold userChangePasswordReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN, #Hpw, #Hhpw, %Hhle⟩
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  iunfold adminBatchAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
  iunfold finishStep at Hfinish
  subst Hbi
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply HBatch as %tx Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
  subst Hti
  iunfold adminCommit at Hcommit
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨#HRd, #HPutU, -, -, -, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %X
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
    have hout : (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) st0 (.err .userNotFound) := by
      simp [stepOf, userChangePasswordF, Hnone]
    ihave Hclose := Hfinish $$ %st0 %(.err .userNotFound) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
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
      exact ⟨Hl0, hout⟩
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
    wp_apply (h_selectPassword st pw hpw) as %pwsl %e ⟨%pwb, #Hpwsl, %Hsel, %Hpwb, %Hpwle⟩
    · isplitr
      · ipureintro; exact Hst
      iexact Hbc
    (try wp_auto)
    cases e with
    | ok ei =>
      -- no password could be selected: `ErrNoPasswordUser`, the step's
      (try wp_auto)
      have hout : (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) st0 (.err .noPasswordUser) := by
        have hok : ¬ selectPwOk pw hpw := fun h => by cases Hsel.2 h
        have hnp : st0.noPw name = false := by rw [← Hur.2.2.2.1]; simpa using Hif
        simp [stepOf, userChangePasswordF, Hur.1, hnp, hok]
      ihave Hclose := Hfinish $$ %st0 %(.err .noPasswordUser) %st0 %(⟨Hl0, hout, Hl0⟩)
      wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
      · ipureintro; exact Hl0
      (try wp_auto)
      iapply HΦ
      iexists b0, sc0

      isplitl [HA]

      · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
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
        exact ⟨Hl0, hout⟩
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
      iapply HPutU $$ %st0 %X %«$r0_ptr» %urN %AuthSess.init %(selectPwBytes pw hpw) [$HL $Hrc $Hsw $Hnu]
      · ipureintro; exact ⟨trivial, by decide, Hpwb, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          userEncode_lt_pw ur urN Hur.2.2.2.2.2 (by
              have := Hlen st0 Hl0 name (by rw [Hur.1]; rfl)
              show name.length ≤ _; unfold backend.maxKeySize at this; omega)
            (by have := Hpwle rfl; show pwb.length ≤ _; unfold reqFieldMax at Hhle; omega) rfl rfl,
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
      inext
      iintro ⟨HL, Hsw, -⟩
      let st1 : AuthState := changePw st0 name (selectPwBytes pw hpw)
      have hput : putUserRec st0 urN (selectPwBytes pw hpw) = st1 :=
        putUserRec_changePw st0 urN _ (by rw [Hur.1, ← Hur.2.1]) Hur.2.2.2.1
      rw [hput]
      (try wp_auto)
      have hnp : st0.noPw name = false := by rw [← Hur.2.2.2.1]; simpa using Hif
      have hstep : userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw) st0 = .next (bump st1) := by
        simp [userChangePasswordF, Hur.1, hnp, Hsel.1 rfl, st1]
      obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
      have Hfit' := (Hfit _ _ rfl hstep).1
      ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw)) st0 (bump st1) Hl0
        (by rw [hstep]; try simp_all) $$ Hcap
      wp_apply Hcommit $$ %st %R %st1 %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
        as ⟨%rev, %Hrev, HL, Hown⟩
      · ipureintro
        refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
        intro hM; exact absurd hM (by simp [HMon])
      have Hl1 := histLast_after M hs st1 rev (fun h => absurd h (by simp [HMon])) Hrev
      imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
      (try wp_auto)
      wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
        (Val #(GoInterface.ok ti)))
      icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
      iapply (h_refresh st R M ti (fun x => Lk x X) ({ st1 with revision := rev } : AuthState) (hs ++ [bump st1]))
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
      ihave Hclose := Hfinish $$ %st0 %(.next (bump st1))
        %({ st1 with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
      wp_apply HUnlock $$ %_ %(hs ++ [bump st1]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
        as ⟨HPost, HT, Hown⟩
      · isplitl [HL]
        · iExactEq HL
          all_goals rfl
        ipureintro; exact Hl1
      (try wp_auto)
      iapply HΦ
      iexists b0, ({ st1 with revision := rev } : AuthState)

      isplitl [HA]

      · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRxU; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
      isplitl [Header state sizeCache unknownFields]
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
        · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
      iunfold adminOutP
      iright
      iexists st0, (.next (bump st1))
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
    iapply HPutU $$ %st0 %X %«$r0_ptr» %urN %AuthSess.init %(none : Option (List w8)) [$HL $Hrc $Hsw $Hnu]
    · ipureintro; exact ⟨trivial, by decide, pwKnown_none _, by rw [Hur.2.1]; exact Hur.2.2.1,
          List.length_pos_iff.2 (Hstep.2.2.2.1 name (by rw [Hur.1]; rfl)), Hlen st0 Hl0 name (by rw [Hur.1]; rfl),
          userEncode_lt_pw ur urN Hur.2.2.2.2.2 (by
              have := Hlen st0 Hl0 name (by rw [Hur.1]; rfl)
              show name.length ≤ _; unfold backend.maxKeySize at this; omega)
            (by simp [urN]) rfl rfl,
          fun x hx => Hstep.2.2.1 name roles Hur.1 x (by simpa [urN, Hur.2.1] using hx)⟩
    inext
    iintro ⟨HL, Hsw, -⟩
    let st1 : AuthState := changePw st0 name (none : Option (List w8))
    have hput : putUserRec st0 urN (none : Option (List w8)) = st1 :=
      putUserRec_changePw st0 urN _ (by rw [Hur.1, ← Hur.2.1]) Hur.2.2.2.1
    rw [hput]
    (try wp_auto)
    have hnp : st0.noPw name = true := by rw [← Hur.2.2.2.1]; simpa using Hif
    have hstep : userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw) st0 = .next (bump st1) := by
      simp [userChangePasswordF, Hur.1, hnp, st1]
    obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
    have Hfit' := (Hfit _ _ rfl hstep).1
    ihave #Hcn := capNextM_step M hs (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw)) st0 (bump st1) Hl0
      (by rw [hstep]; try simp_all) $$ Hcap
    wp_apply Hcommit $$ %st %R %st1 %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
      as ⟨%rev, %Hrev, HL, Hown⟩
    · ipureintro
      refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => Hpk st0 Hl0 h1 h2, ?_⟩
      intro hM; exact absurd hM (by simp [HMon])
    have Hl1 := histLast_after M hs st1 rev (fun h => absurd h (by simp [HMon])) Hrev
    imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
    (try wp_auto)
    wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
      (Val #(GoInterface.ok ti)))
    icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
    iapply (h_refresh st R M ti (fun x => Lk x X) ({ st1 with revision := rev } : AuthState) (hs ++ [bump st1]))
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
    ihave Hclose := Hfinish $$ %st0 %(.next (bump st1))
      %({ st1 with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
    wp_apply HUnlock $$ %_ %(hs ++ [bump st1]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
      as ⟨HPost, HT, Hown⟩
    · isplitl [HL]
      · iExactEq HL
        all_goals rfl
      ipureintro; exact Hl1
    (try wp_auto)
    iapply HΦ
    iexists b0, ({ st1 with revision := rev } : AuthState)

    isplitl [HA]

    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
    isplitl [Header state sizeCache unknownFields]
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
      · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
    iunfold adminOutP
    iright
    iexists st0, (.next (bump st1))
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
  intro st R M P f T Wb hs Pre Q Post r name pw hpw b0 sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Htpa, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) b0 sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.UserChangePassword.wp_proofBatch h_refresh h_selectPassword h_String h_Strings h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r name pw hpw b0 sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $Htpa $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨Hlen, Hok⟩
  iintro !> %resp %err ⟨%b, %sc, Htpa, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe Htpa HPP Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.UserChangePassword.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserChangePassword.spec (GF := GF) (hG := hG) :=
  auth.authStore.UserChangePassword.spec_of_T (auth.authStore.UserChangePassword.wp_proofTie h_commitRevision h_refresh h_selectPassword h_String h_Strings h_Info)

end proof

end EtcdGrove
end Perennial

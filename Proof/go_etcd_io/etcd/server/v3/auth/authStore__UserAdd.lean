/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.RecSize
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserAdd
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__selectPassword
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

theorem auth.authStore.UserAdd.wp_proofTie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserAdd.specT (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name nob b0 sc0 BL
  wp_start as ⟨#Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .userEmpty $$ Hpkg with ⟨%eUE, #HeUE⟩
  icases authErrVar_of_init .userAlreadyExist $$ Hpkg with ⟨%eUAE, #HeUAE⟩
  icases authErrVar_of_init .noPasswordUser $$ Hpkg with ⟨%eNPU, #HeNPU⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  iunfold userAddReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN, ⟨%pw, %hpw, #Hpw, #Hhpw, %Hhle⟩, ⟨%o, #Ho, #Hopts⟩⟩
  iunfold authWRx at HWR
  icases HWR with ⟨⟨%be, Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  ihave #Hbeok' := Hbeok
  iunfold authWBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HBatch, #HFC, -⟩
  subst Hbi
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hnl
  wp_if_destruct
  · -- an empty name
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0
    isplitl [Hcs]
    · iapply csContract_noWriteF P f Pre Q Post (by nofun) $$ Hcs
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRx; iframe HT Hfl Hev Hca Hcsn; iexists (GoInterface.ok bi); iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iunfold adminOutP
    iright
    ihave %Hl := authOwn_exists_last M hs $$ Hown
    obtain ⟨st0, Hl⟩ := Hl
    iexists st0, (.err .userEmpty)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      refine ⟨Hl, ?_⟩
      have : name = [] := by
        cases name with
        | nil => rfl
        | cons a l =>
          exfalso
          have h1 : l.length + 1 < 2 ^ 63 := by simpa using Hnl
          simp only [List.length_cons] at Hif
          word
      simp [stepOf, userAddF, this]
    simp only [outRes]
    iframe Hown
    simp only [authErrOf, AuthErr.var]; iexists eUE; iframe HeUE; ipureintro; rfl
  have hname : name ≠ [] := by
    intro h; subst h; simp at Hif
  clear Hif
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
  icases HRd' with ⟨#HUG, -, #HRE, #HRR, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #name))
  iapply HUG $$ %st0 %name HL
  inext
  iintro %u ⟨HL, Hu⟩
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · -- an existing user
    ihave Hu' := userOut_some _ st0 name Hif $$ Hu
    icases Hu' with ⟨%roles, %ur, %Hur, -⟩
    wp_apply HUnlock $$ %st0 %Post %hs [$HL $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0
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
    iexists st0, (.err .userAlreadyExist)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      refine ⟨Hl0, ?_⟩
      simp [stepOf, userAddF, hname, Hur.1]
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eUAE; iframe HeUAE; ipureintro; rfl
  ihave %Hnone := userOut_null st0 name $$ Hu
  -- the fresh `Options`' size cache goes into its invariant: `R` under an update
  wp_join iprop(|={⊤}=> ∃ (o' : Loc) (b : Bool) (ou : Option GoString), options_ptr ↦ o' ∗
      ⌜o' ≠ null ∧ userOptsUfOk ou ∧ ∀ u, ou = some u → u.length ≤ reqFieldMax⌝ ∗ userOptsIs o' b ou ∗ ⌜b = nob⌝)
    with [options]
  · -- nil options: `&authpb.UserAddOptions{NoPassword: false}`
    ihave %Hpnn := typedPointsto_not_null _ _ _ $$ «$r0»
    imod userOptsIs_freeze ⊤ «$r0_ptr» _ false _ [] _ $$ [«$r0»] with #Hfo
    · iframe «$r0»; iapply ownSlice_nil
    imodintro
    iexists «$r0_ptr», false, some []
    iframe options Hfo
    isplitr
    · ipureintro; exact ⟨Hpnn, userOptsUfOk_empty, fun u hu => by cases hu; simp⟩
    iunfold userOptsLe at Hopts
    icases Hopts with ⟨%ou, -, Hopts⟩
    iunfold userOptsIs at Hopts
    icases Hopts with (%Hn | ⟨%Honn, -⟩)
    · ipureintro; exact Hn.2.1.symm
    · exact absurd rfl Honn
  · -- the request's options
    iunfold userOptsLe at Hopts
    icases Hopts with ⟨%ou, %Hou, #Hopts⟩
    ihave #Hopts2 := Hopts
    iunfold userOptsIs at Hopts2
    icases Hopts2 with (%Hn | ⟨%Honn, -⟩)
    · exact absurd Hn.1 Hif
    imodintro
    iexists o, nob, ou
    iframe options Hopts
    ipureintro; exact ⟨⟨Honn, Hou⟩, rfl⟩
  iintro HR
  imod HR with ⟨%o', %b, %ou, options, %Ho'nn, #Hopts', %Hbnob⟩
  (try wp_auto)
  ihave #Hom := Hopts'
  iunfold userOptsIs at Hom
  icases Hom with (%Hn | ⟨-, %uf, %u, %Hsome, #NoPassword, -, -, -⟩)
  · exact absurd Hn.1 Ho'nn.1
  (try wp_auto)
  cases b
  · -- the password selected
    (try wp_auto)
    ihave #Hbc := auth.authInv_bcryptCost _ _ _ $$ Hinv
    wp_apply (h_selectPassword st pw hpw) as %pwsl %e ⟨%pwb, #Hpwsl, -, -, %Hpwle⟩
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
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRx; iframe HT Hfl Hev Hca Hcsn; iexists (GoInterface.ok bi); iframe Hbe Hbeok
      isplitr
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
        · ileft; ipureintro; rfl
      iunfold adminOutP
      ileft
      iexists .noPasswordUser
      isplitr
      · ipureintro; exact tieStep_same _ _ _ _
      iframe Hown
      isplitr
      · ipureintro; rfl
      simp only [authErrOf, AuthErr.var]
      iexists eNPU; iframe HeNPU; ipureintro; rfl
    | nil =>
      (try wp_auto)
      ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
      have Hstep := (stepOk_at Hok st0 Hl0)
      wp_apply +noauto wp_string_to_bytes as %nsl ⟨Hnsl, -⟩
      ipersist Hnsl
      wp_take_receipt as Hrc
      let urN : UserRec := ⟨name, pwb, [], false, ou, Ho'nn.2.1, nofun⟩
      ihave Hnu : ownUser «$r0_ptr» urN $$ [«$r0»]
      · iunfold ownUser
        iexists _, _, _, _, _, _
        iframe «$r0»
        isplitr
        · iexact Hnsl
        isplitr
        · iexact Hpwsl
        isplitr
        · iapply ownSlice_nil
        · iexact Hopts'
      wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #«$r0_ptr»))
      iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init %none [$HL $Hrc $Hsw $Hnu]
      · ipureintro; exact ⟨trivial, by decide, pwKnown_none _, List.Pairwise.nil, (List.length_pos_iff.2 hname), Hlen,
          userEncode_lt urN (by show name.length ≤ _; unfold backend.maxKeySize at Hlen; omega)
            (by have := Hpwle rfl; show pwb.length ≤ _; unfold reqFieldMax at Hhle; omega) (by simp [urN, EtcdPb.bytesRepSize])
            (fun u hu => by have := Ho'nn.2.2 u hu; unfold reqFieldMax at this; omega), by simp [urN]⟩
      inext
      iintro ⟨HL, Hsw, -⟩
      (try wp_auto)
      subst Hbnob
      have hstep : userAddF name false st0 = .next (bump (putUserRec st0 urN none)) := by
        rw [show putUserRec st0 urN none = addUser st0 name false from rfl]; simp [userAddF, hname, Hnone]
      obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
      have Hfit' := (Hfit _ _ rfl hstep).1
      ihave #Hcn := capNextM_step M hs (userAddF name false) st0 (bump (putUserRec st0 urN none)) Hl0
        (by rw [hstep]; try simp_all) $$ Hcap
      wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw (putUserRec st0 urN none) Post hs st0 BL (fun _ _ => iprop(True)))
        $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
      · isplitr
        · iapply saveRevRb_true
        ipureintro
        refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_putUserRec _ _ _ (Hpk st0 Hl0 h1 h2), ?_⟩
        intro hM; exact absurd hM (by simp [HMon])
      have Hl1 := histLast_after M hs (putUserRec st0 urN none) rev (fun h => absurd h (by simp [HMon])) Hrev
      imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
      wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
        (Val #(GoInterface.ok ti)))
      icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
      iapply (h_refresh st R M ti (fun x => Lk x Post) ({ putUserRec st0 urN none with revision := rev } : AuthState) (hs ++ [bump (putUserRec st0 urN none)]))
        $$ [HL Hca Hown]
      · iframe Hpkg Hinv
        isplitl [Hca]
        · iapply (cacheHalf_of_at _ _ _) $$ Hca Hcsn
        isplitr
        · iapply HRd
        isplitl [HL]
        · iExactEq HL; rfl
        iframe Hsnap
        iframe Hown; ipureintro; exact ⟨permsFit_rev _ rev Hfit', fun _ h => by subst h; exact Hl1⟩
      inext
      iintro ⟨HL, Hca, Hown⟩
      icombine Hown HshR as Hown
      ihave Hown := (authOwnF_split _ _).2 $$ Hown
      (try wp_auto)
      wp_apply h_String _ _ as %f1 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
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
      wp_apply HUnlock $$ %_ %Post %(hs ++ [bump (putUserRec st0 urN none)]) [HL $Hsw $Hown $Hw1 $Hw2]
        as ⟨HPost, HT, Hown⟩
      · isplitl [HL]
        · iExactEq HL; rfl
        ipureintro; exact Hl1
      (try wp_auto)
      iapply HΦ
      iexists b0, ({ putUserRec st0 urN none with revision := rev } : AuthState)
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
      iexists st0, (.next (bump (putUserRec st0 urN none)))
      isplitr
      · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
      isplitr
      · ipureintro; exact ⟨Hl0, hstep.symm⟩
      simp only [outRes]
      iframe Hown
  · -- a no-password user: none
    (try wp_auto)
    ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
    have Hstep := (stepOk_at Hok st0 Hl0)
    wp_apply +noauto wp_string_to_bytes as %nsl ⟨Hnsl, -⟩
    ipersist Hnsl
    wp_take_receipt as Hrc
    let urN : UserRec := ⟨name, [], [], true, ou, Ho'nn.2.1, fun _ => by rw [Hsome]; exact Option.some_ne_none _⟩
    ihave Hnu : ownUser «$r0_ptr» urN $$ [«$r0»]
    · iunfold ownUser
      iexists _, _, _, _, _, _
      iframe «$r0»
      isplitr
      · iexact Hnsl
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSlice_nil
      · iexact Hopts'
    wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #«$r0_ptr»))
    iapply HPutU $$ %st0 %Post %«$r0_ptr» %urN %AuthSess.init %none [$HL $Hrc $Hsw $Hnu]
    · ipureintro; exact ⟨trivial, by decide, pwKnown_none _, List.Pairwise.nil, (List.length_pos_iff.2 hname), Hlen,
          userEncode_lt urN (by show name.length ≤ _; unfold backend.maxKeySize at Hlen; omega)
            (by simp [urN]) (by simp [urN, EtcdPb.bytesRepSize])
            (fun u hu => by have := Ho'nn.2.2 u hu; unfold reqFieldMax at this; omega), by simp [urN]⟩
    inext
    iintro ⟨HL, Hsw, -⟩
    (try wp_auto)
    subst Hbnob
    have hstep : userAddF name true st0 = .next (bump (putUserRec st0 urN none)) := by
      rw [show putUserRec st0 urN none = addUser st0 name true from rfl]; simp [userAddF, hname, Hnone]
    obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
    have Hfit' := (Hfit _ _ rfl hstep).1
    ihave #Hcn := capNextM_step M hs (userAddF name true) st0 (bump (putUserRec st0 urN none)) Hl0
      (by rw [hstep]; try simp_all) $$ Hcap
    wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw (putUserRec st0 urN none) Post hs st0 BL (fun _ _ => iprop(True)))
      $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
    · isplitr
      · iapply saveRevRb_true
      ipureintro
      refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_putUserRec _ _ _ (Hpk st0 Hl0 h1 h2), ?_⟩
      intro hM; exact absurd hM (by simp [HMon])
    have Hl1 := histLast_after M hs (putUserRec st0 urN none) rev (fun h => absurd h (by simp [HMon])) Hrev
    imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
    wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
      (Val #(GoInterface.ok ti)))
    icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
    iapply (h_refresh st R M ti (fun x => Lk x Post) ({ putUserRec st0 urN none with revision := rev } : AuthState) (hs ++ [bump (putUserRec st0 urN none)]))
      $$ [HL Hca Hown]
    · iframe Hpkg Hinv
      isplitl [Hca]
      · iapply (cacheHalf_of_at _ _ _) $$ Hca Hcsn
      isplitr
      · iapply HRd
      isplitl [HL]
      · iExactEq HL; rfl
      iframe Hsnap
      iframe Hown; ipureintro; exact ⟨permsFit_rev _ rev Hfit', fun _ h => by subst h; exact Hl1⟩
    inext
    iintro ⟨HL, Hca, Hown⟩
    icombine Hown HshR as Hown
    ihave Hown := (authOwnF_split _ _).2 $$ Hown
    (try wp_auto)
    wp_apply h_String _ _ as %f1 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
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
    wp_apply HUnlock $$ %_ %Post %(hs ++ [bump (putUserRec st0 urN none)]) [HL $Hsw $Hown $Hw1 $Hw2]
      as ⟨HPost, HT, Hown⟩
    · isplitl [HL]
      · iExactEq HL; rfl
      ipureintro; exact Hl1
    (try wp_auto)
    iapply HΦ
    iexists b0, ({ putUserRec st0 urN none with revision := rev } : AuthState)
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
    iexists st0, (.next (bump (putUserRec st0 urN none)))
    isplitr
    · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
    isplitr
    · ipureintro; exact ⟨Hl0, hstep.symm⟩
    simp only [outRes]
    iframe Hown


theorem auth.authStore.UserAdd.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserAdd.spec (GF := GF) (hG := hG) :=
  auth.authStore.UserAdd.spec_of_T (auth.authStore.UserAdd.wp_proofTie h_commitRevision h_refresh h_selectPassword h_String h_Info)

end proof

end EtcdGrove
end Perennial

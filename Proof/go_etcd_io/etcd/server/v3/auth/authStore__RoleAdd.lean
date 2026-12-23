/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.RecSize
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleAdd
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

/-- RoleAdd uses the same locked operations with either kind of close. -/
theorem auth.authStore.RoleAdd.wp_proofBatch
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (name : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ roleAddReqIs r name ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (roleAddF name)) Close ∗
      ⌜stepOk M hs (stepOf (roleAddF name))⌝ ∗ capNextM M hs (stepOf (roleAddF name)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleAdd")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthRoleAddResponse resp err ∗ adminOutP M hs (stepOf (roleAddF name)) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r name b0 sc0 be
  wp_start as ⟨#Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .roleEmpty $$ Hpkg with ⟨%eRE, #HeRE⟩
  icases authErrVar_of_init .roleAlreadyExist $$ Hpkg with ⟨%eRAE, #HeRAE⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  iunfold roleAddReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN⟩
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  iunfold adminBatchAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
  iunfold finishStep at Hfinish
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
    isplitl [Hpre]
    · iright; iframe Hpre; ipureintro; nofun
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iunfold adminOutP
    iright
    ihave %Hl := authOwn_exists_last M hs $$ Hown
    obtain ⟨st0, Hl⟩ := Hl
    iexists st0, (.err .roleEmpty)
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
      simp [stepOf, roleAddF, this]
    simp only [outRes]
    iframe Hown
    simp only [authErrOf, AuthErr.var]; iexists eRE; iframe HeRE; ipureintro; rfl
  have hname : name ≠ [] := by
    intro h; subst h; simp at Hif
  clear Hif
  wp_apply HBatch as %tx Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
  subst Hti
  iunfold adminCommit at Hcommit
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨#HRd, -, -, #HPutR, -, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %X
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨-, #HUGR, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetRole" ti.v)) (Val #name))
  iapply HUGR $$ %st0 %name HL
  inext
  iintro %rl ⟨HL, Hrl⟩
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · -- an existing role
    ihave Hrl' := roleOut_some _ st0 name Hif $$ Hrl
    icases Hrl' with ⟨%ps, %rr, %Hrr, -⟩
    have hout : (stepOf (roleAddF name)) st0 (.err .roleAlreadyExist) := by
      simp [stepOf, roleAddF, hname, Hrr.1]
    ihave Hclose := Hfinish $$ %st0 %(.err .roleAlreadyExist) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0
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
    iexists st0, (.err .roleAlreadyExist)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      exact ⟨Hl0, hout⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eRAE; iframe HeRAE; ipureintro; rfl
  ihave %Hnone := roleOut_null st0 name $$ Hrl
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have Hstep := (stepOk_at Hok st0 Hl0)
  wp_apply +noauto wp_string_to_bytes as %nsl ⟨Hnsl, -⟩
  ipersist Hnsl
  wp_take_receipt as Hrc
  let rrN : RoleRec := ⟨name, []⟩
  ihave Hnr : ownRole «$r0_ptr» rrN $$ [«$r0»]
  · iunfold ownRole
    iexists _, _, _, [], _
    iframe «$r0»
    isplitr
    · iexact Hnsl
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; rfl
    · simp only [List.zip_nil_left]; iapply BigSepL.bigSepL_nil.2; itrivial
  wp_bind (App (Val #(methods ti.ty go!"UnsafePutRole" ti.v)) (Val #«$r0_ptr»))
  iapply HPutR $$ %st0 %X %«$r0_ptr» %rrN %rrN.toRole %AuthSess.init [$HL $Hrc $Hsw $Hnr]
  · ipureintro; exact ⟨trivial, by decide, (List.length_pos_iff.2 hname), Hlen, rfl,
      by first | exact List.Pairwise.nil | simp [rrN, RoleRec.toRole],
      roleEncode_lt_nil name (by unfold backend.maxKeySize at Hlen; omega)⟩
  inext
  iintro ⟨HL, Hsw, -⟩
  (try wp_auto)
  have hstep : roleAddF name st0 = .next (bump (putRole st0 name [])) := by
    simp [roleAddF, hname, Hnone]
  obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
  ihave #Hcn := capNextM_step M hs (roleAddF name) st0 (bump (putRole st0 rrN.name rrN.toRole)) Hl0
    (by rw [hstep]; simp [rrN, RoleRec.toRole]) $$ Hcap
  wp_apply Hcommit $$ %st %R %(putRole st0 rrN.name rrN.toRole) %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
    as ⟨%rev, %Hrev, HL, Hown⟩
  · ipureintro
    refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_putRole _ _ _ (Hpk st0 Hl0 h1 h2) (by simp [rrN, RoleRec.toRole]), ?_⟩
    intro hM; exact absurd hM (by simp [HMon])
  have Hl1 := histLast_after M hs (putRole st0 rrN.name rrN.toRole) rev (fun h => absurd h (by simp [HMon])) Hrev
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
  ihave Hclose := Hfinish $$ %st0 %(.next (bump (putRole st0 rrN.name rrN.toRole)))
    %({ (putRole st0 rrN.name rrN.toRole) with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
  wp_apply HUnlock $$ %_ %(hs ++ [bump (putRole st0 rrN.name rrN.toRole)]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
    as ⟨HPost, HT, Hown⟩
  · isplitl [HL]
    · iExactEq HL; rfl
    ipureintro; exact Hl1
  (try wp_auto)
  by_cases hc : b0 = true ∧ sc0 = st0
  · ihave Hca := cacheAt_congr st M sc0 ({ putRole st0 rrN.name rrN.toRole with revision := rev })
      (by rw [hc.2]; rfl) (fun u => by
        rw [hc.2]; exact (userPerms_putRole_empty st0 name Hnone u).symm) $$ Hca
    ihave ⟨Hown, #Hsn'⟩ := authSnap_of_own_last M _ _ Hl1 $$ Hown
    iapply HΦ
    iexists b0, ({ putRole st0 rrN.name rrN.toRole with revision := rev } : AuthState)
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hsn'; iframe Hbe Hbeok
    isplitl [Header state sizeCache unknownFields]
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
      · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
    iunfold adminOutP
    iright
    iexists st0, (.next (bump (putRole st0 name [])))
    isplitr
    · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
    isplitr
    · ipureintro; exact ⟨Hl0, hstep.symm⟩
    simp only [outRes]
    isplitl [Hown]
    · iExactEq Hown
      all_goals rfl
    · ipureintro; trivial
  · iapply HΦ
    iexists b0, sc0
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
    isplitl [Header state sizeCache unknownFields]
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
      · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
    iunfold adminOutP
    iright
    iexists st0, (.next (bump (putRole st0 name [])))
    isplitr
    · ipureintro; exact tieStep_keep' M hs _ b0 sc0 st0 _ Hl0 Hl1 rfl (permView_putRole_empty st0 name Hnone) hc
    isplitr
    · ipureintro; exact ⟨Hl0, hstep.symm⟩
    simp only [outRes]
    isplitl [Hown]
    · iExactEq Hown
      all_goals rfl
    · ipureintro; trivial

theorem auth.authStore.RoleAdd.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleAdd.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name b0 sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (stepOf (roleAddF name)) b0 sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.RoleAdd.wp_proofBatch h_String h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r name b0 sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨Hlen, Hok⟩
  iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe HPP Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.RoleAdd.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleAdd.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleAdd.specT_of_TB (auth.authStore.RoleAdd.wp_tieB h_commitRevision h_String h_Info)

theorem auth.authStore.RoleAdd.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleAdd.spec (GF := GF) (hG := hG) :=
  auth.authStore.RoleAdd.spec_of_T (auth.authStore.RoleAdd.wp_tie h_commitRevision h_String h_Info)

end proof

end EtcdGrove
end Perennial

module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSessionStoreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModelDefs
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove.authReal

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- The role and its revision are written in one session. A duplicate still
runs the hook and closes at the unchanged state. An empty name skips the lock
and returns the unspent precondition. -/
theorem roleAdd_session
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (γa : AuthNames) (Pr : backend.Data → IProp GF) (final : AuthState) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R (.on γa) ∗ roleAddReqIs r name ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ authOwn (.on γa) hs ∗ authWRxU st (.on γa) T b0 sc0 be ∗ Wb ∗ Wb ∗ batchSessionAt be (.on γa) P f T Wb Pr BL ∗
      Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗ sessionClose P Q Post Pr final ∗
      ⌜∀ x, hs.getLast? = some x → outState x (roleAddF name x) = final⌝ ∗
      ⌜stepOk (.on γa) hs (stepOf (roleAddF name))⌝ ∗ capNextM (.on γa) hs (stepOf (roleAddF name)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleAdd")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st (.on γa) T b sc be ∗
      respOk etcdserverpb.AuthRoleAddResponse resp err ∗ adminOutP (.on γa) hs (stepOf (roleAddF name)) noExtra err (tieStep (.on γa) hs b0 sc0 b sc) }} := by
  intro st R γa Pr final P f T Wb hs Pre Q Post r name b0 sc0 be BL
  let M := AuthMode.on γa
  wp_start as ⟨#Hinv, #Hr, %Hlen, Hown, HWR, Hw1, Hw2, Hbatch, Hpre, Hrun, Hclose, %Hfinal, %Hok, #Hcap⟩
  have HMon : M.isOn = true := rfl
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
  iunfold batchSessionAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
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
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLk⟩
  subst Hti
  ihave #Hsession := HLk
  iunfold batchSession at HLk
  icases HLk with ⟨#HLock, #Hops, #HUnlock⟩
  ihave Hops := Hops $$ %Q
  iunfold batchOps at Hops
  icases Hops with ⟨#HRd, -, -, #HPutR, -, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %Pre %Q [$Hpre $Hrun $HT]
  inext
  iintro ⟨%st0, HL, Hsw, HI⟩
  ihave ⟨Hown, %Hl0⟩ := authOwn_lockI_join M hs st0 $$ Hown HI
  have hend := Hfinal st0 Hl0
  ihave #HRd' := HRd $$ %iprop(True)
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
    have he : st0 = final := by simpa [roleAddF, hname, Hrr.1, outState] using hend
    clear hend
    subst final
    ihave ⟨Hown, HI⟩ := authOwnF_lockI_split M hs st0 Hl0 $$ Hown
    wp_apply HUnlock $$ %st0 %Q %Post %AuthSess.init [$HL $Hclose $Hsw $HI $Hw1 $Hw2] as ⟨HPost, HT⟩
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
      refine ⟨Hl0, ?_⟩
      simp [stepOf, roleAddF, hname, Hrr.1]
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
  iapply HPutR $$ %st0 %iprop(True) %«$r0_ptr» %rrN %rrN.toRole %AuthSess.init [$HL $Hrc $Hsw $Hnr]
  · ipureintro; exact ⟨trivial, by decide, (List.length_pos_iff.2 hname), Hlen, rfl,
      by first | exact List.Pairwise.nil | simp [rrN, RoleRec.toRole]⟩
  inext
  iintro ⟨HL, Hsw, -⟩
  (try wp_auto)
  have hstep : roleAddF name st0 = .next (bump (putRole st0 name [])) := by
    simp [roleAddF, hname, Hnone]
  obtain ⟨Hrevfit, -, -⟩ := Hstep
  ihave #Hcn := capNextM_step M hs (roleAddF name) st0 (bump (putRole st0 rrN.name rrN.toRole)) Hl0
    (by rw [hstep]; simp [rrN, RoleRec.toRole]) $$ Hcap
  let pending := putRole st0 rrN.name rrN.toRole
  have he : bump pending = final := by rw [hstep] at hend; exact hend
  clear hend
  subst final
  have hkeys : permKeysOk pending :=
    permKeysOk_putRole _ _ _ (Hpk st0 Hl0 HMon (by nofun)) (by simp [rrN, RoleRec.toRole])
  wp_apply (commitRevision_session st R γa ti P f T Wb Pr Lk Sw BL Q hs st0 pending
    Hl0 rfl Hrevfit hkeys) $$ [$Hinv $Hsession $HL $Hown $Hcn] as ⟨HL, HI, Hown⟩
  have Hl1 : histLast M (hs ++ [bump pending]) (bump pending) := by simp [histLast, M]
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
  wp_apply HUnlock $$ %(bump pending) %Q %Post %_ [$HL $Hclose $Hsw $HI $Hw1 $Hw2] as ⟨HPost, HT⟩
  (try wp_auto)
  by_cases hc : b0 = true ∧ sc0 = st0
  · ihave Hca := cacheAt_congr st M sc0 (bump pending)
      (by rw [hc.2]; rfl) (fun u => by
        rw [hc.2]; exact (userPerms_putRole_empty st0 name Hnone u).symm) $$ Hca
    ihave ⟨Hown, #Hsn'⟩ := authSnap_of_own_last M _ _ Hl1 $$ Hown
    iapply HΦ
    iexists b0, (bump pending)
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


end proof

end EtcdGrove.authReal
end Perennial

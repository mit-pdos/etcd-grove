/-
`UserAdd.specTSure` (the auth plan's E2y, 2026-10-26): E2s's `UserAdd.specT` (the admin side's
halves of the flag and the cache kept tied to the latest state) and E2u's `UserAdd.specSure` (a
request whose password choice cannot fail, `userAddSure`, never gets `ErrNoPasswordUser`) in one
triple: `specT`'s with `userAddSure` in the precondition and the step's outcome alone (`noExtra`)
in the post. The proof is `UserAdd.wp_proofTie`'s with `wp_proofSure`'s `selectPassword` case. Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.RecSize
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserAdd
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__selectPassword
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__UserAdd_sure
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `UserAdd.specT` of a request whose password choice cannot fail (`userAddSure`): no
`ErrNoPasswordUser` (`noExtra`). -/
abbrev auth.authStore.UserAdd.specTSure : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString) (nob : Bool) (b0 : Bool) (sc0 : AuthState) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ userAddReqIs r name nob ∗ userAddSure r ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ authOwn M hs ∗ authWRx st M P f T Wb b0 sc0 (BL := BL) ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL ∗
      ⌜stepOk M hs (stepOf (userAddF name nob))⌝ ∗ capNextM M hs (stepOf (userAddF name nob)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserAdd")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRx st M P f T Wb b sc (BL := BL) ∗
      respOk etcdserverpb.AuthUserAddResponse resp err ∗ adminOutP M hs (stepOf (userAddF name nob)) noExtra err (tieStep M hs b0 sc0 b sc) }}

/-- `UserAdd.specTSure` keeping the store's backend `be` (`authWRxB`; the auth plan's E3l). -/
abbrev auth.authStore.UserAdd.specTSureB : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString) (nob : Bool) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ userAddReqIs r name nob ∗ userAddSure r ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ authOwn M hs ∗ authWRxB st M P f T Wb b0 sc0 be (BL := BL) ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL ∗
      ⌜stepOk M hs (stepOf (userAddF name nob))⌝ ∗ capNextM M hs (stepOf (userAddF name nob)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserAdd")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxB st M P f T Wb b sc be (BL := BL) ∗
      respOk etcdserverpb.AuthUserAddResponse resp err ∗ adminOutP M hs (stepOf (userAddF name nob)) noExtra err (tieStep M hs b0 sc0 b sc) }}

theorem auth.authStore.UserAdd.specTSure_of_TB [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]
    (h : auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG)) :
    auth.authStore.UserAdd.specTSure (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name nob b0 sc0 BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, #Hsure, %Hlen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
  ihave ⟨%be, HWR⟩ := authWRx_B st M P f T Wb b0 sc0 BL $$ HWR
  iapply (h st R M P f T Wb hs Pre Q Post r name nob b0 sc0 be BL) $$ [Hown HWR Hw1 Hw2 Hcs]
  · iframe; iframe #; ipureintro; exact ⟨Hlen, Hok⟩
  iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hrest⟩
  iapply HΦ
  iexists b, sc
  iframe HPP Hrest
  iapply authWRx_of_B $$ HWR

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- UserAdd uses the same locked operations with either kind of close. -/
theorem auth.authStore.UserAdd.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (name : GoString) (nob : Bool) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ userAddReqIs r name nob ∗ userAddSure r ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (userAddF name nob)) Close ∗
      ⌜stepOk M hs (stepOf (userAddF name nob))⌝ ∗ capNextM M hs (stepOf (userAddF name nob)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserAdd")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthUserAddResponse resp err ∗ adminOutP M hs (stepOf (userAddF name nob)) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r name nob b0 sc0 be
  wp_start as ⟨#Hinv, #Hr, #Hsure, %Hlen, Hown, HWR, Hw1, Hw2, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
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
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
  subst Hti
  iunfold adminCommit at Hcommit
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨#HRd, #HPutU, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %X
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
    ihave Hclose := Hfinish $$ %st0 %(.err .userAlreadyExist) %st0
      %(⟨Hl0, by simp [stepOf, userAddF, hname, Hur.1], Hl0⟩)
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
    wp_apply (h_selectPassword st pw hpw) as %pwsl %e ⟨%pwb, #Hpwsl, %Hsel, -, %Hpwle⟩
    · isplitr
      · ipureintro; exact Hst
      iexact Hbc
    (try wp_auto)
    cases e with
    | ok ei =>
      -- impossible: the password choice cannot fail (`userAddSure`)
      iunfold userAddSure at Hsure
      icases Hsure with ⟨%pw2, %hpw2, %o2, %b2, #Hpw2, #Hhpw2, #Ho2, #Hb2, %Hsp⟩
      icombine Hpw Hpw2 gives %Epw
      icombine Hhpw Hhpw2 gives %Ehpw
      icombine Ho Ho2 gives %Eo
      subst Epw Ehpw Eo
      ihave #HoptsA := userOptsLe_at _ _ $$ Hopts
      ihave %Eb := userOptsAt_agree o nob b2 $$ HoptsA Hb2
      subst Eb
      rcases pwSureP_ok Hsp with Hnb | Hsok
      · simp_all
      · cases Hsel.2 Hsok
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
      iapply HPutU $$ %st0 %X %«$r0_ptr» %urN %AuthSess.init %none [$HL $Hrc $Hsw $Hnu]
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
      wp_apply Hcommit $$ %st %R %(putUserRec st0 urN none) %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
        as ⟨%rev, %Hrev, HL, Hown⟩
      · ipureintro
        refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_putUserRec _ _ _ (Hpk st0 Hl0 h1 h2), ?_⟩
        intro hM; exact absurd hM (by simp [HMon])
      have Hl1 := histLast_after M hs (putUserRec st0 urN none) rev (fun h => absurd h (by simp [HMon])) Hrev
      imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
      wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
        (Val #(GoInterface.ok ti)))
      icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
      iapply (h_refresh st R M ti (fun x => Lk x X) ({ putUserRec st0 urN none with revision := rev } : AuthState) (hs ++ [bump (putUserRec st0 urN none)]))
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
      ihave Hclose := Hfinish $$ %st0 %(.next (bump (putUserRec st0 urN none)))
        %({ putUserRec st0 urN none with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
      wp_apply HUnlock $$ %_ %(hs ++ [bump (putUserRec st0 urN none)]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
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
      · iunfold authWRxU; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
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
    iapply HPutU $$ %st0 %X %«$r0_ptr» %urN %AuthSess.init %none [$HL $Hrc $Hsw $Hnu]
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
    wp_apply Hcommit $$ %st %R %(putUserRec st0 urN none) %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
      as ⟨%rev, %Hrev, HL, Hown⟩
    · ipureintro
      refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_putUserRec _ _ _ (Hpk st0 Hl0 h1 h2), ?_⟩
      intro hM; exact absurd hM (by simp [HMon])
    have Hl1 := histLast_after M hs (putUserRec st0 urN none) rev (fun h => absurd h (by simp [HMon])) Hrev
    imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
    wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
      (Val #(GoInterface.ok ti)))
    icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
    iapply (h_refresh st R M ti (fun x => Lk x X) ({ putUserRec st0 urN none with revision := rev } : AuthState) (hs ++ [bump (putUserRec st0 urN none)]))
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
    ihave Hclose := Hfinish $$ %st0 %(.next (bump (putUserRec st0 urN none)))
      %({ putUserRec st0 urN none with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
    wp_apply HUnlock $$ %_ %(hs ++ [bump (putUserRec st0 urN none)]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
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
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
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

theorem auth.authStore.UserAdd.wp_tieSureB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name nob b0 sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, #Hsure, %Hlen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (stepOf (userAddF name nob)) b0 sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.UserAdd.wp_proofBatch h_refresh h_selectPassword h_String h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r name nob b0 sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hsure $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨Hlen, Hok⟩
  iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe HPP Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.UserAdd.wp_tieSure
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserAdd.specTSure (GF := GF) (hG := hG) :=
  auth.authStore.UserAdd.specTSure_of_TB (auth.authStore.UserAdd.wp_tieSureB h_commitRevision h_refresh h_selectPassword h_String h_Info)

end proof

end EtcdGrove
end Perennial

/-
Proof of the spec of the same name (the auth plan's S4b, 2026-10-24). Lean-first (no Rocq
counterpart). The loop over the user's roles keeps those other than the revoked one
(`List.filter`), in order, so the roles stay sorted.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.RecSize
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserRevokeRole
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Logger__Error
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminLemmas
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

/-- UserRevokeRole uses the same locked operations with either kind of close. -/
theorem auth.authStore.UserRevokeRole.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (name role : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      userRevokeRoleReqIs r name role ∗ ⌜userKeysOk M hs⌝ ∗ authOwn M hs ∗
      authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (userRevokeRoleF b0 name role)) Close ∗
      ⌜∀ en : Bool, stepOk M hs (stepOf (userRevokeRoleF en name role))⌝ ∗
      capNextM M hs (stepOf (userRevokeRoleF b0 name role)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserRevokeRole")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthUserRevokeRoleResponse resp err ∗ ∃ en : Bool, ⌜en = b0⌝ ∗ enabledVerdict M en ∗
      adminOutP M hs (stepOf (userRevokeRoleF en name role)) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r name role en sc0 be
  wp_start as ⟨#Hinv, #Hr, %Hnamelen, Hown, HWR, Hw1, Hw2, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .userNotFound $$ Hpkg with ⟨%eUNF, #HeUNF⟩
  icases authErrVar_of_init .invalidAuthMgmt $$ Hpkg with ⟨%eIAM, #HeIAM⟩
  icases authErrVar_of_init .roleNotGranted $$ Hpkg with ⟨%eRNG, #HeRNG⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  iunfold userRevokeRoleReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN, #HR⟩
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
  wp_join (Q := fun v => iprop(⌜v = #(decide (en = true ∧ name = go!"root" ∧ role = go!"root"))⌝ ∗
      auth.aF go!"enabled" st ↦{DFrac.own (1 : Qp).half} en ∗ r_ptr ↦ r ∗ as_ptr ↦ st))
    at (if: _ then _ else #false) with [Hen r «as»] as ⟨%Hv, Hen, r, «as»⟩
  · cases en
    · (try wp_auto)
      iframe
      ipureintro; simp
    · (try wp_auto)
      (try wp_if_destruct)
      all_goals (try wp_auto)
      all_goals (iframe; ipureintro; simp_all)
  subst Hv
  wp_if_destruct
  · -- `root`'s root role with auth enabled: refused
    obtain ⟨Hen1, Hroot, Hrole⟩ := Hif
    subst Hen1
    (try wp_auto)
    wp_apply h_String _ _ as %f1 -
    (try wp_auto)
    wp_apply h_String _ _ as %f2 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h_Error
    · iexact Hlgnn
    (try wp_auto)
    iapply HΦ
    iexists true, sc0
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
      simp [stepOf, userRevokeRoleF, rootRole, Hroot, Hrole]
    simp only [outRes]
    iframe Hown
    simp only [authErrOf, AuthErr.var]; iexists eIAM; iframe HeIAM; ipureintro; rfl
  have hnr : ¬ (en = true ∧ name = rootRole ∧ role = rootRole) := Hif
  clear Hif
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
    have hout : (stepOf (userRevokeRoleF en name role)) st0 (.err .userNotFound) := by
      simp [stepOf, userRevokeRoleF, hnr, Hnone]
    ihave Hclose := Hfinish $$ %st0 %(.err .userNotFound) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists en, sc0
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
  ihave Hu' := auth.userOut_some_named _ st0 name Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  obtain ⟨Hlook, Hurn, Hurr, Hsorted, Hunp, Hukn, Hule⟩ := Hur
  iunfold ownUser at Hu
  icases Hu with ⟨%ums, %unm, %upw, %url, %uo, %usc, Hup, #Hunm, #Hupw, #Hurl, #Huo⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hup
  icases typedPointsto_split _ _ _ $$ Hup with Hup
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hup
  (try wp_auto)
  obtain ⟨uu, huu⟩ : ∃ uu, uu = «$r0_ptr» := ⟨_, rfl⟩
  subst huu
  irename «$r0» => Huu
  irename «as» => Has
  irename : (iprop("_" ∷ True) : IProp GF) => Hjunk
  iclear Hjunk
  ihave %Hrl := ownSlice_len _ _ _ $$ Hurl
  -- the roles loop: the updated user's roles are those seen so far but `role`
  let urec : GoSlice → authpb.User := fun sl =>
    { state' := zeroValDef, Name' := unm, Password' := upw, Roles' := sl, Options' := uo,
      unknownFields' := slice.nil, sizeCache' := 0 }
  ihave IH : iprop(∃ (n : w64) (rv : GoString) (sl : GoSlice),
      "i" ∷ i_ptr ↦ n ∗
      "role" ∷ role_ptr ↦ rv ∗
      "Huu" ∷ uu ↦ urec sl ∗
      "Hsl" ∷ sl ↦* ((ur.roles.take (sint.nat n)).filter (fun r => decide (r ≠ role))) ∗
      "Hslc" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ ur.roles.length⌝)
    $$ [i role Huu]
  · iexists W64 0, _, slice.nil
    iframe
    isplitl []
    · rw [show List.take (sint.nat (W64 0)) ur.roles = [] from rfl, List.filter_nil]
      iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro; word
  wp_for IH
  wp_if_destruct
  · -- another role
    have hlt : sint.Z n < sint.Z url.len := by
      first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
    have hn : sint.nat n < ur.roles.length := by rw [Hrl.1]; word
    obtain ⟨x, hx⟩ : ∃ x, ur.roles[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hn⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z url.len := ⟨Hn.1, hlt⟩
    (try wp_auto)
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index url (sint.Z n) ur.roles .discard x Hn.1 $$ [$Hurl] as -
    · iframe; ipureintro; exact hx
    (try wp_auto)
    have hsucc : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    wp_if_destruct
    · -- the revoked role: skipped
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + W64 1, x, sl
      iframe
      isplitl [Hsl]
      · have hx' : ¬ (x ≠ role) := by first | exact fun h => h Hif | (intro h; exact h (by simpa using Hif)) | simpa using Hif
        rw [hsucc, auth.filter_take_succ _ _ _ _ hx, if_neg hx', List.append_nil]; iexact Hsl
      ipureintro; constructor <;> word
    · -- kept
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoString) [x]
      isplitr
      · ipureintro; rfl
      iintro %xs ⟨Hxs, -⟩
      (try wp_auto)
      wp_apply wp_slice_append sl _ _ [x] (DFrac.own 1) $$ [$Hsl $Hslc $Hxs] as %sl' ⟨Hsl, Hslc, -⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + W64 1, x, sl'
      iframe
      isplitl [Hsl]
      · rw [hsucc, auth.filter_take_succ _ _ _ _ hx, if_pos (show x ≠ role from Hif)]
        iExactEq Hsl
        all_goals simp
      ipureintro; constructor <;> word
  -- the loop is over: every role seen
  have hall : sint.nat n = ur.roles.length := by
    have : ¬ sint.Z n < sint.Z url.len := by
      first | exact Hif | exact fun h => Hif (by simpa using h)
    rw [Hrl.1]; word
  rw [hall, List.take_length] at *
  obtain ⟨roles', hroles'⟩ : ∃ l, l = ur.roles.filter (fun r => decide (r ≠ role)) := ⟨_, rfl⟩
  ihave Hsl : sl ↦* roles' $$ [Hsl]
  · rw [hroles']; iexact Hsl
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  (try wp_auto)
  have hlen_iff := auth.filter_ne_length_eq_iff ur.roles role
  rw [← hroles'] at hlen_iff
  wp_if_destruct
  · -- nothing revoked: `ErrRoleNotGranted`
    have hnot : role ∉ ur.roles := by
      apply hlen_iff.mp
      have h1 := Hsll.1; have h2 := Hrl.1
      first | (rw [h1, h2]; word) | (revert Hif; word) | omega
    have hout : (stepOf (userRevokeRoleF en name role)) st0 (.err .roleNotGranted) := by
      have : role ∉ roles := Hurr ▸ hnot
      simp [stepOf, userRevokeRoleF, hnr, Hlook, this]
    ihave Hclose := Hfinish $$ %st0 %(.err .roleNotGranted) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists en, sc0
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
    iexists st0, (.err .roleNotGranted)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      exact ⟨Hl0, hout⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eRNG; iframe HeRNG; ipureintro; rfl
  have hin : role ∈ ur.roles := by
    refine Classical.byContradiction fun hnot => ?_
    apply Hif
    have h1 := (hlen_iff.mpr hnot)
    have h2 := Hsll.1; have h3 := Hrl.1
    first | (congr 1; word) | word | (rw [h2, h3]; congr 1; word)
  -- the updated user put
  imod (ownSlice_persist _ _ _) $$ Hsl with #Hsl'
  have hsorted' : roles'.Pairwise go.GoStringLt := by rw [hroles']; exact (Hurr ▸ Hsorted).filter _
  wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #uu))
  iapply HPutU $$ %st0 %X %uu
    %({ ur with roles := roles' } : UserRec) %AuthSess.init %(st0.pws !! name)
    [HL Hrc Hsw Huu]
  · iframe HL Hrc Hsw
    isplitl [Huu]
    · iunfold ownUser
      iexists zeroValDef, unm, upw, sl, uo, (0 : w32)
      iframe Huu Hunm Hupw Hsl' Huo
    ipureintro
    refine ⟨trivial, by decide, Hukn, hsorted', by
        rw [Hurn]; exact List.length_pos_iff.2 ((stepOk_at (Hok en) st0 Hl0).2.2.2.1 name (by rw [Hlook]; rfl)),
      by rw [Hurn]; exact Hnamelen st0 Hl0 name (by rw [Hlook]; rfl),
      by rw [hroles']; exact userEncode_lt_filter ur _ Hule, fun x hx => ?_⟩
    rw [hroles'] at hx
    exact (stepOk_at (Hok en) st0 Hl0).2.2.1 name roles Hlook x (Hurr ▸ (List.mem_filter.1 hx).1)
  inext
  iintro ⟨HL, Hsw, Huu⟩
  (try wp_auto)
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have Hstep := stepOk_at (Hok en) st0 Hl0
  have hstep : userRevokeRoleF en name role st0 = .next (bump (putUser st0 name roles')) := by
    have : role ∈ roles := Hurr ▸ hin
    simp only [userRevokeRoleF, hnr, Hlook, this, if_false, if_true, hroles', Hurr]
  ihave HL : Lk (putUser st0 name roles') X $$ [HL]
  · iExactEq HL
    rw [putUserRec_same st0 ({ ur with roles := roles' } : UserRec) _
      (by show ur.noPassword = st0.noPw ur.name; rw [Hunp, Hurn]) (by show _ = st0.pws !! ur.name; rw [Hurn])]
    rw [Hurn]
  obtain ⟨Hrevfit, Hfit, -⟩ := Hstep
  have Hfit' := (Hfit _ _ rfl hstep).1
  ihave #Hcap1 := Hcap
  ihave #Hcn := capNextM_step M hs (userRevokeRoleF en name role) st0 (bump (putUser st0 name roles')) Hl0
    (by rw [hstep]; try simp_all) $$ Hcap1
  wp_apply Hcommit $$ %st %R %(putUser st0 name roles') %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
    as ⟨%rev, %Hrev, HL, Hown⟩
  · ipureintro
    refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_putUser _ _ _ (Hpk st0 Hl0 h1 h2), ?_⟩
    intro hM; exact absurd hM (by simp [HMon])
  have Hl1 := histLast_after M hs (putUser st0 name roles') rev (fun h => absurd h (by simp [HMon])) Hrev
  imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
  (try wp_auto)
  wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
    (Val #(GoInterface.ok ti)))
  icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
  iapply (h_refresh st R M ti (fun x => Lk x X)
      ({ putUser st0 name roles' with revision := rev } : AuthState) (hs ++ [bump (putUser st0 name roles')]))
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
  wp_apply h_String _ _ as %f1 -
  (try wp_auto)
  wp_apply h_Strings _ _ as %f2 -
  (try wp_auto)
  iunfold ownUser at Huu
  icases Huu with ⟨%ums', %unm', %upw', %url', %uo', %usc', Huu, -, -, -, -⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Huu
  icases typedPointsto_split _ _ _ $$ Huu with Huu
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Huu
  (try wp_auto)
  wp_apply h_Strings _ _ as %f3 -
  (try wp_auto)
  wp_apply h_String _ _ as %f4 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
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
  ihave Hclose := Hfinish $$ %st0 %(.next (bump (putUser st0 name roles')))
    %({ (putUser st0 name roles') with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
  wp_apply HUnlock $$ %_ %(hs ++ [bump (putUser st0 name roles')]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
    as ⟨HPost, HT, Hown⟩
  · isplitl [HL]
    · iExactEq HL
      all_goals rfl
    ipureintro; exact Hl1
  (try wp_auto)
  iapply HΦ
  iexists en, ({ putUser st0 name roles' with revision := rev } : AuthState)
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
  iexists st0, (.next (bump (putUser st0 name roles')))
  isplitr
  · ipureintro; exact tieStep_refresh M hs _ _ sc0 _ st0 Hl0 Hl1 rfl
  isplitr
  · ipureintro; exact ⟨Hl0, hstep.symm⟩
  simp only [outRes]
  isplitl [Hown]
  · iExactEq Hown
    all_goals rfl
  · ipureintro; trivial

theorem auth.authStore.UserRevokeRole.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserRevokeRole.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name role en sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, %Hnamelen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (stepOf (userRevokeRoleF en name role)) en sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.UserRevokeRole.wp_proofBatch h_refresh h_String h_Strings h_Error h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r name role en sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨Hnamelen, Hok⟩
  iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe HPP Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.UserRevokeRole.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserRevokeRole.specT (GF := GF) (hG := hG) :=
  auth.authStore.UserRevokeRole.specT_of_TB (auth.authStore.UserRevokeRole.wp_tieB h_commitRevision h_refresh h_String h_Strings h_Error h_Info)

theorem auth.authStore.UserRevokeRole.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.UserRevokeRole.spec (GF := GF) (hG := hG) :=
  auth.authStore.UserRevokeRole.spec_of_T (auth.authStore.UserRevokeRole.wp_tie h_commitRevision h_refresh h_String h_Strings h_Error h_Info)

end proof

end EtcdGrove
end Perennial

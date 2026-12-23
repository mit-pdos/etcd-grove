/-
Proof of the spec of the same name (the auth plan's S5, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Authenticate
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Proof.go_etcd_io.etcd.server.v3.auth.Reads
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__IsAuthEnabled
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Revision
public import Spec.go_etcd_io.etcd.server.v3.auth.redactToken
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Check
public import Spec.go_uber_org.zap.zapcore.CheckedEntry__Write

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

/-- **`Authenticate`, over the store's backend `be` and a frame `F`** (C1's A2, 2026-10-28; D67, 2026-12-13: with the
no-write continuation, `Pre` alone in place of `csContractA P f Pre Q Post BL`, as `Authenticate` writes nothing): the
proof of `Authenticate.spec` and `Authenticate.specTB`, which differ in the write resource's halves
of the flag and the cache (`authWR`'s, `authWRxB`'s at their values): `Authenticate` reads neither
(`IsAuthEnabled` reads the flag under `enabledMu`'s read lock), so they are the frame `F`. Its error
is `nil` or one of the package's. (zeldovich-4, codex-1 #92 7688440732) Of the backend's contract only `GetUser`
(`authGetUserOk`): `spec`'s caller projects it out of the write contract (`authGetUserOk_of_wbackendOk`). -/
theorem auth.authStore.Authenticate.wp_proofCore
    (h_IsAuthEnabled : auth.authStore.IsAuthEnabled.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_redactToken : auth.redactToken.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Check : zap.Logger.Check.spec (GF := GF) (hG := hG))
    (h_Write : zapcore.CheckedEntry.Write.spec (GF := GF) (hG := hG))
    (st : Loc) (R : IProp GF) (M : AuthMode) (T F : IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (ctx : GoInterface) (username password : GoString)
    (be : AuthBackend) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
        enabledRd st M ∗ authOwn M hs ∗
        (aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ authGetUserOk be M T) ∗ T ∗ F ∗
        Pre ∗ authnCtx M ctx username ∗ ⌜userKeysOk M hs⌝ }}
      (App (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"Authenticate"))
        (Val #ctx)) (Val #username)) (Val #password))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ Pre) ∗ enabledRd st M ∗
        authOwn M hs ∗ (aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ authGetUserOk be M T) ∗
        T ∗ F ∗ (⌜err = GoInterface.nil⌝ ∨ ∃ e : AuthErr, ⌜e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝ ∗ authErrOf e err) ∗
        authenticated M hs username resp err }} := by
  wp_start as ⟨#Hinv, Hen, Hown, ⟨Hbe, #Hbeok⟩, HT, HF, Hcs, Hctx, %Hkeys⟩
  icases authErrVar_of_init .authNotEnabled $$ Hpkg with ⟨%eNE, #HeNE⟩
  icases authErrVar_of_init .authFailed $$ Hpkg with ⟨%eAF, #HeAF⟩
  ihave #HfNE := authErrOf_intro .authNotEnabled eNE $$ HeNE
  ihave #HfAF := authErrOf_intro .authFailed eAF $$ HeAF
  simp only [AuthErr.var]
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hzapc : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, ⟨%tp, #Htp, #Htpok⟩, -, -⟩
  ihave #Hbeok' := Hbeok
  iunfold authGetUserOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HGetUser, -⟩
  subst Hbi
  (try wp_auto)
  wp_apply (h_IsAuthEnabled st R M) $$ [$Hinv $Hen] as %en ⟨Hen, #Hev⟩
  cases en
  · -- auth disabled
    (try wp_auto)
    iapply HΦ
    isplitl [Hcs]
    · iright; iexact Hcs
    iframe Hen Hown
    iframe Hbe Hbeok HT HF
    isplitr
    · iright; iexists .authNotEnabled; iframe HfNE; ipureintro; decide
    iunfold authenticated
    ileft
    isplitr
    · ipureintro; exact ⟨by simp, rfl⟩
    iapply auth.notEnabled_of_verdict $$ Hev
  -- enabled: not an off mode, so the provider's contract (#89 1d.2)
  ihave %HMon := enabledVerdict_true_isOn M $$ Hev
  ihave Htpok := tokenProviderOk_F _ _ HMon $$ Htpok; iunfold tokenProviderOkF at Htpok
  icases Htpok with ⟨%Atp, %tpi, %Htpi, -, -, -, -, #HAssign, -⟩
  subst Htpi
  (try wp_auto)
  -- `GetUser` is the backend's read transaction: the hook does not run (`Pre` kept)
  ihave HPost : iprop(Post ∨ Pre) $$ [Hcs]
  · iright; iexact Hcs
  wp_bind (App (Val #(methods bi.ty go!"GetUser" bi.v)) (Val #username))
  iapply HGetUser $$ %hs %username [$HT $Hown]
  inext
  iintro %u ⟨HT, Hown, %sta, %Hl, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · -- no such user
    ihave %Hnone := userOut_null sta username $$ Hu
    (try wp_auto)
    iapply HΦ
    isplitl [HPost]
    · iexact HPost
    iframe Hen Hown
    iframe Hbe Hbeok HT HF
    isplitr
    · iright; iexists .authFailed; iframe HfAF; ipureintro; decide
    iunfold authenticated
    ileft
    isplitr
    · ipureintro; exact ⟨by simp, rfl⟩
    iapply (auth.notEnabled_of_authErr_ne M .authFailed (by decide) _) $$ Hpkg HfAF
  ihave Hu' := userOut_some u sta username Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  have Hule : username.length ≤ userNameMax :=
    Nat.le_trans (Hkeys sta Hl username (by simp [Hur.1])) maxKeySize_le_userNameMax
  iunfold ownUser at Hu
  icases Hu with ⟨%s1, %n, %pw, %rl, %o, %sc, Hp, #Hn, #Hpw, #Hrl, #Ho⟩
  iunfold userOptsIs at Ho
  icases Ho with (%Ho | ⟨%Hon, %uf2, %u2, -, #NoPassword, -, -, -⟩)
  · obtain ⟨Ho, -⟩ := Ho
    subst Ho
    (try wp_auto)
    (try wp_auto)
    wp_apply (h_Revision st R M (some hs)) $$ [$Hinv Hown] as %rev ⟨Hown, -, -⟩
    · iunfold authOwnOpt; iexact Hown
    iunfold authOwnOpt at Hown
    (try wp_auto)
    wp_bind (App (App (App (Val #(methods tpi.ty go!"assign" tpi.v)) (Val #ctx)) (Val #username)) (Val #rev))
    iapply HAssign $$ %ctx %username %rev [Hctx]
    · iframe Hctx; ipureintro; exact Hule
    inext
    iintro %tok %err Htok
    (try wp_auto)
    cases err with
    | ok ei =>
      icases Htok with (⟨%Hn, -⟩ | ⟨-, %e, %HeNE, #He⟩)
      · cases Hn
      (try wp_auto)
      iapply HΦ
      isplitl [HPost]
      · iexact HPost
      iframe Hen Hown
      iframe Hbe Hbeok HT HF
      isplitr
      · iright; iexists e; iframe He; ipureintro; exact HeNE.2
      iunfold authenticated
      ileft
      isplitr
      · ipureintro; exact ⟨by simp, rfl⟩
      iapply (auth.notEnabled_of_authErr_ne M e HeNE.1 _) $$ Hpkg He
    | nil =>
      icases Htok with (⟨-, #Htok, %Htip⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      (try wp_auto)
      (try wp_auto)
      -- (sweep repairs 1, R1-2) at `DebugLevel` (`W8 (-1)`), below `DPanicLevel`
      wp_apply h_Check as %ce Hce
      · iframe #
        ipureintro; exact ⟨_, rfl, by decide⟩
      (try wp_auto)
      wp_if_destruct
      · -- no entry to write
        (try wp_auto)
        irename «$r0» => Hrl
        generalize «$r0_ptr» = rl at *
        (try wp_auto)
        iapply HΦ
        isplitl [HPost]
        · iexact HPost
        iframe Hen Hown
        iframe Hbe Hbeok HT HF
        isplitr
        · ileft; ipureintro; rfl
        iunfold authenticated
        iright
        isplitr
        · ipureintro; rfl
        iexists tok, _
        iframe Hrl
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iframe Htok Hev
        ipureintro; exact ⟨⟨sta, Hl, by simp [Hur.1]⟩, Htip⟩
      · wp_apply h_redactToken _ as %fp -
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
        icases Hce with (%Hcn | Hce)
        · exact absurd Hcn Hif
        wp_apply h_Write $$ [Hce]
        · iframe #; iexact Hce
        (try wp_auto)
        irename «$r0» => Hrl
        generalize «$r0_ptr» = rl at *
        (try wp_auto)
        iapply HΦ
        isplitl [HPost]
        · iexact HPost
        iframe Hen Hown
        iframe Hbe Hbeok HT HF
        isplitr
        · ileft; ipureintro; rfl
        iunfold authenticated
        iright
        isplitr
        · ipureintro; rfl
        iexists tok, _
        iframe Hrl
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iframe Htok Hev
        ipureintro; exact ⟨⟨sta, Hl, by simp [Hur.1]⟩, Htip⟩
  · (try wp_auto)
    have hd : decide (o = null) = false := decide_eq_false Hon
    rw [hd]
    (try wp_auto)
    (try wp_auto)
    cases hnp : ur.noPassword
    rotate_left
    · -- a no-password user
      (try wp_auto)
      iapply HΦ
      isplitl [HPost]
      · iexact HPost
      iframe Hen Hown
      iframe Hbe Hbeok HT HF
      isplitr
      · iright; iexists .authFailed; iframe HfAF; ipureintro; decide
      iunfold authenticated
      ileft
      isplitr
      · ipureintro; exact ⟨by simp, rfl⟩
      iapply (auth.notEnabled_of_authErr_ne M .authFailed (by decide) _) $$ Hpkg HfAF
    (try wp_auto)
    wp_apply (h_Revision st R M (some hs)) $$ [$Hinv Hown] as %rev ⟨Hown, -, -⟩
    · iunfold authOwnOpt; iexact Hown
    iunfold authOwnOpt at Hown
    (try wp_auto)
    wp_bind (App (App (App (Val #(methods tpi.ty go!"assign" tpi.v)) (Val #ctx)) (Val #username)) (Val #rev))
    iapply HAssign $$ %ctx %username %rev [Hctx]
    · iframe Hctx; ipureintro; exact Hule
    inext
    iintro %tok %err Htok
    (try wp_auto)
    cases err with
    | ok ei =>
      icases Htok with (⟨%Hn, -⟩ | ⟨-, %e, %HeNE, #He⟩)
      · cases Hn
      (try wp_auto)
      iapply HΦ
      isplitl [HPost]
      · iexact HPost
      iframe Hen Hown
      iframe Hbe Hbeok HT HF
      isplitr
      · iright; iexists e; iframe He; ipureintro; exact HeNE.2
      iunfold authenticated
      ileft
      isplitr
      · ipureintro; exact ⟨by simp, rfl⟩
      iapply (auth.notEnabled_of_authErr_ne M e HeNE.1 _) $$ Hpkg He
    | nil =>
      icases Htok with (⟨-, #Htok, %Htip⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      (try wp_auto)
      (try wp_auto)
      -- (sweep repairs 1, R1-2) at `DebugLevel` (`W8 (-1)`), below `DPanicLevel`
      wp_apply h_Check as %ce Hce
      · iframe #
        ipureintro; exact ⟨_, rfl, by decide⟩
      (try wp_auto)
      wp_if_destruct
      · -- no entry to write
        (try wp_auto)
        irename «$r0» => Hrl
        generalize «$r0_ptr» = rl at *
        (try wp_auto)
        iapply HΦ
        isplitl [HPost]
        · iexact HPost
        iframe Hen Hown
        iframe Hbe Hbeok HT HF
        isplitr
        · ileft; ipureintro; rfl
        iunfold authenticated
        iright
        isplitr
        · ipureintro; rfl
        iexists tok, _
        iframe Hrl
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iframe Htok Hev
        ipureintro; exact ⟨⟨sta, Hl, by simp [Hur.1]⟩, Htip⟩
      · wp_apply h_redactToken _ as %fp -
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
        icases Hce with (%Hcn | Hce)
        · exact absurd Hcn Hif
        wp_apply h_Write $$ [Hce]
        · iframe #; iexact Hce
        (try wp_auto)
        irename «$r0» => Hrl
        generalize «$r0_ptr» = rl at *
        (try wp_auto)
        iapply HΦ
        isplitl [HPost]
        · iexact HPost
        iframe Hen Hown
        iframe Hbe Hbeok HT HF
        isplitr
        · ileft; ipureintro; rfl
        iunfold authenticated
        iright
        isplitr
        · ipureintro; rfl
        iexists tok, _
        iframe Hrl
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iframe Htok Hev
        ipureintro; exact ⟨⟨sta, Hl, by simp [Hur.1]⟩, Htip⟩

theorem auth.authStore.Authenticate.wp_proof
    (h_IsAuthEnabled : auth.authStore.IsAuthEnabled.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_redactToken : auth.redactToken.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Check : zap.Logger.Check.spec (GF := GF) (hG := hG))
    (h_Write : zapcore.CheckedEntry.Write.spec (GF := GF) (hG := hG)) :
    auth.authStore.Authenticate.spec (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post ctx username password BL
  iintro %Φ ⟨#Hpkg, #Hinv, Hen, Hown, HWR, Hcs, Hctx, %Hkeys⟩ HΦ
  iunfold authWR at HWR
  icases HWR with ⟨⟨%be, Hbe⟩, HT, Henh, Hca⟩
  -- the no-write core: the hook's run and the close are not needed
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨Hcs, -, -⟩
  icases Hbe with ⟨Hbe, #Hok⟩
  ihave #Hgu := auth.authGetUserOk_of_wbackendOk be M P f T Wb _ BL $$ Hok
  iapply (auth.authStore.Authenticate.wp_proofCore h_IsAuthEnabled h_Revision h_redactToken h_String
      h_Check h_Write st R M T iprop(enabledHalf st M ∗ cacheHalf st M) hs Pre Post ctx
      username password be) $$ [$Hpkg $Hinv $Hen $Hown $Hbe $HT $Hcs $Hctx Henh Hca]
  · iframe Henh Hca Hgu; ipureintro; exact Hkeys
  inext
  iintro %resp %err ⟨HPP, Hen, Hown, ⟨Hbe, -⟩, HT, ⟨Henh, Hca⟩, -, Hau⟩
  iapply HΦ
  iframe HPP Hen Hown Hau
  iunfold authWR; iframe HT Henh Hca; iexists be; iframe Hbe Hok

/-- **`Authenticate.specTB`** (C1's A2): `wp_proofCore` with the halves at their values as the frame. -/
theorem auth.authStore.Authenticate.wp_tieB
    (h_IsAuthEnabled : auth.authStore.IsAuthEnabled.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_redactToken : auth.redactToken.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Check : zap.Logger.Check.spec (GF := GF) (hG := hG))
    (h_Write : zapcore.CheckedEntry.Write.spec (GF := GF) (hG := hG)) :
    auth.authStore.Authenticate.specTB (GF := GF) (hG := hG) := by
  intro st R M T hs Pre ctx username password b0 sc0 be
  iintro %Φ ⟨#Hpkg, #Hinv, Hen, Hown, HWR, Hcs, Hctx, %Hkeys⟩ HΦ
  iunfold authWRxU at HWR
  icases HWR with ⟨Hbe, HT, Hfl, #Hev, Hca, #Hsn⟩
  iapply (auth.authStore.Authenticate.wp_proofCore h_IsAuthEnabled h_Revision h_redactToken h_String
      h_Check h_Write st R M T iprop(flagAt st M b0 ∗ cacheAt st M sc0) hs Pre Pre ctx
      username password be) $$ [$Hpkg $Hinv $Hen $Hown $Hbe $HT $Hcs $Hctx Hfl Hca]
  · iframe Hfl Hca; ipureintro; exact Hkeys
  inext
  iintro %resp %err ⟨HPP, Hen, Hown, Hbe, HT, ⟨Hfl, Hca⟩, #He, Hau⟩
  iapply HΦ
  iframe Hen Hown Hau He
  isplitl [HPP]
  · icases HPP with (HPP | HPP) <;> iexact HPP
  iunfold authWRxU; iframe Hbe HT Hfl Hev Hca Hsn

end proof

end EtcdGrove
end Perennial

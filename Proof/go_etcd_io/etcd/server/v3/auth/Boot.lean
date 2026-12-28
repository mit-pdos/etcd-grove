/-
**The auth store at the server's boot, in the mode `on γa`** (the auth plan's E2e, 2026-10-25;
`notes/decisions.md`, "E2e of the auth plan"). Lean-first (no Rocq counterpart).

`newAuthStore_on` (`NewAuthStoreOn.lean`) takes the auth names `γa` with the admin side's
authority and the other half of the latest state's ghost variable from its caller, and the
backend's contracts (`authBackendOk`, `authWBackendOkR`, `CreateAuthBuckets`) for those names. At
the server's boot nobody has the names yet: `newAuthStore_boot` allocates them (`authBoot_alloc`)
over the boot state `bootState` (disabled, revision `0`, no user, no role: the buckets created
empty), with the token provider's names `γt`, `γf` (the simple provider's, `tokenSimple_new`),
hands the batch lock's half of the history (`authLockI`) to the backend, and runs
`newAuthStore_on`.

**What only D22 can prove** is the named premise `authSchemaBoot`: given the lock's half at the
boot state, schema's auth backend meets the store's backend contracts for the new names (the real
backend keeps `∃ st, buckets(st) ∗ authLockI M st` under its batch lock; `notes/decisions.md`,
"S4f of the auth plan", the list of what D22 discharges). The token provider's contract for the
names (`tokenProviderOkA`) is a premise for any names with the provider's `γt`, `γf`, which the
simple provider meets (`tokenSimple_okA`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.NewAuthStoreOn
public import Proof.go_etcd_io.etcd.server.v3.auth.Fuel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

theorem bootState_permKeysOk : permKeysOk bootState := by
  intro r ps h
  simp [bootState] at h

theorem bootState_permsFit : permsFit bootState := by
  intro u roles h
  simp [bootState] at h

/-- The boot state is small (`Fuel.lean`, the auth plan's E2l). -/
theorem bootState_small : authSmall bootState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, [], List.nodup_nil, ?_, ?_⟩ <;>
    simp [bootState, permsOn, rolesUtf8, namesOk]

section ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- **The auth names at boot**: a history of the boot state alone, with the token names `γt`,
`γf`: the admin side's authority, the other half of the latest state's ghost variable (the store's
revision invariant takes it, `newAuthStore_on`) and the batch lock's half of the history at the
boot state (the backend's, `authSchemaBoot`). -/
theorem authBoot_alloc (γt γf γy : GName) :
    ⊢ |==> ∃ γa : AuthNames, ⌜γa.tok = γt ∧ γa.fresh = γf ∧ γa.rdy = γy⌝ ∗
      authOwn (GF := GF) (.on γa) [bootState] ∗ authStoreInit γa [bootState] bootState ∗
      authLockI (.on γa) bootState ∗ capAuth γa [bootState, bump bootState] ∗
      capNext (.on γa) [bootState] (bump bootState) ∗
      -- (2026-11-03, the auth-on snapshot plan's P3) the current backend's name, unset, the
      -- succession right and the realization's half of the published index's authority
      (∃ γ0 : GName × GName × GName, ghostVar γa.bk 1 γ0) ∗ token γa.succ ∗
      authPubQ γa (1 : Qp).half 0 := by
  iintro
  imod (authHist_alloc (GF := GF) γt γf γy [bootState] bootState [bootState, bump bootState]
    (by intro st h; rw [List.mem_singleton] at h; subst h; exact bootState_permKeysOk))
    with ⟨%γa, %Hγ, Hh, Hc1, Hc2, Hp, He, Hk, Hq, Hcap, #Hcl, Hbk, Hsucc, Hrt, Hop⟩
  imodintro
  iexists γa
  isplitr
  · ipureintro; exact Hγ
  ihave HF : authOwnF (.on γa) [bootState] $$ [Hh Hc1]
  · simp only [authOwnF]
    iframe Hh
    iexists bootState; iframe Hc1; ipureintro; rfl
  icases authOwnF_lockI_split (.on γa) [bootState] bootState rfl $$ HF with ⟨Hown, HI⟩
  icases authPubAuth_halves γa 0 $$ Hp with ⟨Hp, Hp'⟩
  iframe Hown HI Hcap Hbk Hsucc Hp'
  isplitl [Hc2 Hp He Hk Hq Hrt Hop]
  · iunfold authStoreInit; iframe Hc2 Hp Hq Hrt Hop; isplitr
    · iapply (capLb_le γa [bootState] (by simp)) $$ Hcl
    isplitl [He]
    · iexists false; iframe He
    iexists ((null : Loc), 0); iframe Hk
  · simp only [capNext, List.cons_append, List.nil_append]; iexact Hcl

/-- **The auth names' boot authorities, given** (#50 F7 S2, P-A1): what `authHist_alloc` allocates at the boot
history `[bootState]` and the cap `[bootState, bump bootState]`, under names the caller already holds (the
distributed start allocates them per member, `authNamesFreshD`): the history's whole authority, the latest
state's ghost variable, the published index's authority at `0`, the `enabled` field's and permission cache's
ghost variables, the cap's authority, the current backend's name (unset), the succession token and the
readers' tickets' authority. Not the token names (`tok`, `fresh`: the provider's) nor the readiness cell
(`rdy`: the server's). -/
def authBootFresh (γa : AuthNames) : IProp GF :=
  iprop(monoListAuthOwn γa.hist 1 [bootState] ∗ ghostVar γa.cur 1 bootState ∗ authPubAuth γa 0 ∗
    ghostVar γa.fen 1 false ∗ ghostVar γa.fca 1 ((null : Loc), 0) ∗
    capAuth γa [bootState, bump bootState] ∗
    (∃ γ0 : GName × GName × GName, ghostVar γa.bk 1 γ0) ∗ token γa.succ ∗ ownTokAuth γa.rdt 0 ∗
    dghostVar γa.cl (DFrac.own 1) false)

/-- **`authBoot_alloc` at given names** (#50 F7 S2, P-A1): its conclusion, from `authBootFresh γa`. -/
theorem authBoot_given (γa : AuthNames) :
    authBootFresh (GF := GF) γa ⊢ |==> (
      authOwn (.on γa) [bootState] ∗ authStoreInit γa [bootState] bootState ∗
      authLockI (.on γa) bootState ∗ capAuth γa [bootState, bump bootState] ∗
      capNext (.on γa) [bootState] (bump bootState) ∗
      (∃ γ0 : GName × GName × GName, ghostVar γa.bk 1 γ0) ∗ token γa.succ ∗
      authPubQ γa (1 : Qp).half 0) := by
  unfold authBootFresh
  iintro ⟨Hh0, Hc, Hp, He, Hk, Hcap, Hbk, Hsucc, Hrt, Hop⟩
  icases (authHist_full γa [bootState]).1 $$ Hh0 with ⟨Hh0, Hq⟩
  icases (ghostVar_split_half γa.cur 1 bootState).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases capAuth_lb γa _ $$ Hcap with ⟨Hcap, #Hcl⟩
  ihave Hh : authHist γa [bootState] $$ [Hh0]
  · unfold authHist; iframe Hh0; ipureintro
    intro st h; rw [List.mem_singleton] at h; subst h; exact bootState_permKeysOk
  ihave Hc1 : authCurHalf γa bootState $$ [Hc1]
  · unfold authCurHalf; iexact Hc1
  ihave Hc2 : authCurHalf γa bootState $$ [Hc2]
  · unfold authCurHalf; iexact Hc2
  imodintro
  ihave HF : authOwnF (.on γa) [bootState] $$ [Hh Hc1]
  · simp only [authOwnF]
    iframe Hh
    iexists bootState; iframe Hc1; ipureintro; rfl
  icases authOwnF_lockI_split (.on γa) [bootState] bootState rfl $$ HF with ⟨Hown, HI⟩
  icases authPubAuth_halves γa 0 $$ Hp with ⟨Hp, Hp'⟩
  iframe Hown HI Hcap Hbk Hsucc Hp'
  isplitl [Hc2 Hp He Hk Hq Hrt Hop]
  · iunfold authStoreInit; iframe Hc2 Hp Hq Hrt Hop; isplitr
    · iapply (capLb_le γa [bootState] (by simp)) $$ Hcl
    isplitl [He]
    · iexists false; iframe He
    iexists ((null : Loc), 0); iframe Hk
  · simp only [capNext, List.cons_append, List.nil_append]; iexact Hcl

/-- **`authBoot_given` at a restart** (no-mode N3 m5a, item 2): the boot authorities moved on to the
history `[bootState, bump bootState]`, what a first start leaves (`NewAuthStore`'s committed revision `1`),
for a store constructed over buckets already at `bump bootState` (`Revision() ≠ 0`, so no
`commitRevision`). The cap is the boot's; no permission for a further step is needed (`newAuthStore_on`
takes `capNext` only at revision `0`). -/
theorem authBoot_givenR (γa : AuthNames) :
    authBootFresh (GF := GF) γa ⊢ |==> (
      authOwn (.on γa) [bootState, bump bootState] ∗
      authStoreInit γa [bootState, bump bootState] (bump bootState) ∗
      authLockI (.on γa) (bump bootState) ∗ capAuth γa [bootState, bump bootState] ∗
      (∃ γ0 : GName × GName × GName, ghostVar γa.bk 1 γ0) ∗ token γa.succ ∗
      authPubQ γa (1 : Qp).half 0) := by
  unfold authBootFresh
  iintro ⟨Hh0, Hc, Hp, He, Hk, Hcap, Hbk, Hsucc, Hrt, Hop⟩
  imod (monoListAuthOwn_update (γ := γa.hist) (l := [bootState]) [bootState, bump bootState]
    (List.prefix_append [bootState] [bump bootState])) $$ Hh0 with ⟨Hh0, -⟩
  imod (ghostVar_update (bump bootState) γa.cur bootState) $$ Hc with Hc
  icases (authHist_full γa [bootState, bump bootState]).1 $$ Hh0 with ⟨Hh0, Hq⟩
  icases (ghostVar_split_half γa.cur 1 (bump bootState)).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases capAuth_lb γa _ $$ Hcap with ⟨Hcap, #Hcl⟩
  ihave Hh : authHist γa [bootState, bump bootState] $$ [Hh0]
  · unfold authHist; iframe Hh0; ipureintro
    intro st h
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
    rcases h with rfl | rfl
    · exact bootState_permKeysOk
    · exact permKeysOk_bump _ bootState_permKeysOk
  ihave Hc1 : authCurHalf γa (bump bootState) $$ [Hc1]
  · unfold authCurHalf; iexact Hc1
  ihave Hc2 : authCurHalf γa (bump bootState) $$ [Hc2]
  · unfold authCurHalf; iexact Hc2
  imodintro
  ihave HF : authOwnF (.on γa) [bootState, bump bootState] $$ [Hh Hc1]
  · simp only [authOwnF]
    iframe Hh
    iexists bump bootState; iframe Hc1; ipureintro; rfl
  icases authOwnF_lockI_split (.on γa) [bootState, bump bootState] (bump bootState) rfl $$ HF
    with ⟨Hown, HI⟩
  icases authPubAuth_halves γa 0 $$ Hp with ⟨Hp, Hp'⟩
  iframe Hown HI Hcap Hbk Hsucc Hp'
  iunfold authStoreInit; iframe Hc2 Hp Hq Hrt Hop; isplitr
  · iapply (capLb_le γa [bootState, bump bootState] List.prefix_rfl) $$ Hcl
  isplitl [He]
  · iexists false; iframe He
  iexists ((null : Loc), 0); iframe Hk

/-- **A right to issue a token, minted** from the rights' authority (`tokenSimple_new` gives it,
empty, with the provider): one for any token not minted before. The server's apply thread, which
runs `Authenticate`, would hold the authority and mint the right of the token it is about to issue
(`<prefix>.<raft index>`, the index unique per entry). -/
theorem tokFresh_mint (γa : AuthNames) (m : GMap GoString GoString) (token user : GoString)
    (h : m.lookup token = none) :
    ghostMapAuth (GF := GF) γa.tok 1 m ⊢
      |==> (ghostMapAuth γa.tok 1 (m.insert token user) ∗ tokFresh γa token user) := by
  iintro H
  unfold tokFresh
  imod (ghost_map_insert token user h) $$ H with ⟨Ha, He⟩
  imodintro
  iframe Ha
  iexact He

end ghost

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What D22 discharges at boot** (a named premise of `newAuthStore_boot`; see the file
header): for any auth names with the token names `γt`, `γf`, the batch lock's half of the history
at the boot state makes schema's auth backend `ab` (`bi`) meet the store's backend contracts for
those names: the read side for the reader resource `R`, the write side (`authWBackendOkR`) at the
batch lock's contract `P f` with the write token `T`, and `CreateAuthBuckets` as one transaction
keeping `T` and spending one write-back token `Wb` (auth-schema-fix F1). The read side is of fresh backend names `γc`, with their whole currency (the auth-on
snapshot plan's Prove step, 2026-11-03: the read contract is per backend). -/
def authSchemaBoot (ab : GoInterface) (bi : GoInterfaceOk) (γt γf : GName) (R P : IProp GF)
    (f : GoFunc) (T Wb : IProp GF) (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(∀ γa : AuthNames, ⌜γa.tok = γt ∧ γa.fresh = γf⌝ -∗ authLockI (.on γa) bootState -∗
    |==> ((∃ γc : AuthBkNames, authBackendOk ab R (.on γa) γc ∗ authCur γc 1) ∗
      authWBackendOkR ab (.on γa) P f T Wb (BL := BL) ∗
      □ ({{ T ∗ Wb }} (App (Val #(methods bi.ty go!"CreateAuthBuckets" bi.v)) (Val #()))
        {{ RET #(); T }})))

/-- **The token provider `tp`'s contract for any names with its token names** `γt`, `γf`
(persistent; the simple provider's, `tokenSimple_okA`), with its admin resource `A`. -/
def tokenProviderBoot (tp : GoInterface) (γt γf : GName) (A : IProp GF) : IProp GF :=
  iprop(□ ∀ γa : AuthNames, ⌜γa.tok = γt ∧ γa.fresh = γf⌝ -∗ tokenProviderOkA tp (.on γa) A)

instance tokenProviderBoot_persistent (tp : GoInterface) (γt γf : GName) (A : IProp GF) :
    Persistent (tokenProviderBoot tp γt γf A) := by
  unfold tokenProviderBoot; infer_instance

/-- **The admin side's fuel at the store's start** (the auth plan's E2l, `Fuel.lean`): the history
`newAuthStore_boot` gives, `[bootState, bump bootState]`, from no receipt. -/
theorem authFuel_boot : ⊢ |==> authFuel (GF := GF) [bootState, bump bootState] :=
  authFuel_init _ (bump bootState) rfl (authSmall_bump _ bootState_small)
    (by simp [bump, bootState])

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

set_option maxRecDepth 16384 in
/-- **`NewAuthStore(lg, be, tp, cost)` at the server's boot, in the mode `on γa`** (see the file
header): the names allocated over the boot state, the store's invariant, the admin side's write
resource, the provider's share and the admin side's authority at the history `[bootState, bump
bootState]` (the constructor's `commitRevision` of the revision `0`), with the names' token parts
the provider's and the readiness cell at the caller's `γy` (auth-schema-fix S1: the token
provider's request side waits for its shot, `tpReady`; a caller holding a readiness invariant at
`γy` can use the store's request side, the S1 re-review's M1). It takes four write-back tokens `Wb` (`CreateAuthBuckets` one, the batch
transaction's `Unlock` two, `ForceCommit` one: auth-schema-fix F1). -/
theorem newAuthStore_boot
    (h_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_commit : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_metrics : auth.authStore.setupMetricsReporter.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (lg : Loc) (ab tp : GoInterface) (cost : w64) (bi : GoInterfaceOk) (γt γf γy : GName)
    (R P : IProp GF) (f : GoFunc) (T Wb A Pre Q Post : IProp GF)
    -- (D67 step 3b) the batch lock's read lent to the contract's hook (ledger 4ca16693ab7)
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
        ⌜ab = GoInterface.ok bi⌝ ∗ authSchemaBoot ab bi γt γf R P f T Wb BL ∗
        T ∗ Wb ∗ Wb ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL ∗ tokenProviderBoot tp γt γf A ∗ A }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
        (Val #ab)) (Val #tp)) (Val #cost))
    {{ (st : GoInterface), RET #st; ∃ (γa : AuthNames) (stp : Loc),
        ⌜γa.tok = γt ∧ γa.fresh = γf ∧ γa.rdy = γy⌝ ∗ ⌜st = authIface stp⌝ ∗ authInv stp R (.on γa) ∗
        authWR stp (.on γa) P f T Wb (BL := BL) ∗ tpAdmin stp (.on γa) ∗ Post ∗
        authOwn (.on γa) [bootState, bump bootState] ∗ capAuth γa [bootState, bump bootState] ∗
        storeReadSlots (Int.toNat sync.rwmutex.actualMaxReaders) stp R γa }} := by
  wp_start_folded as ⟨#Hlg, %Hab, HD, HT, Hw1, Hw2, Hw3, Hw4, Hcs, #Htp, HA⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  imod (authBoot_alloc (GF := GF) γt γf γy) with
    ⟨%γa, %Hγ3, Hown, Hcur, HI, Hcap, #Hcn, ⟨%γ0, Hbk⟩, -, -⟩
  have Hγ : γa.tok = γt ∧ γa.fresh = γf := ⟨Hγ3.1, Hγ3.2.1⟩
  iunfold authSchemaBoot at HD
  ihave HD' := HD $$ %γa [] HI
  · ipureintro; exact Hγ
  imod HD' with ⟨⟨%γc, #Hrd, Hcu⟩, #Hw, #Hcr⟩
  -- the current backend's names: the store's half (the other half, the apply thread's, unused)
  imod (ghostVar_update γc γa.bk γ0) $$ Hbk with Hbk
  icases (ghostVar_split_half γa.bk 1 γc).1 $$ Hbk with ⟨Hbk, -⟩
  iunfold tokenProviderBoot at Htp
  ihave #HtpA := Htp $$ %γa []
  · ipureintro; exact Hγ
  ihave #Hcn' : ∀ _h : bootState.revision = 0, capNext (.on γa) [bootState] (bump bootState) $$ []
  · iintro %_; iexact Hcn
  ihave #HRb0 := saveRevRb0_true (GF := GF) (.on γa)
  wp_apply (newAuthStore_on h_Warn h_Int h_Revision h_commit h_metrics h_refresh lg ab tp cost bi
      γa γc R P f T Wb A Pre Q Post [bootState] bootState rfl bootState_permsFit
      ⟨bootState, List.mem_singleton_self _, rfl⟩ (Int.toNat sync.rwmutex.actualMaxReaders)
      (Nat.le_refl _) BL)
      $$ [$Hpkg $Hrd Hbk $Hcu $Hw $HRb0 $Hcr $HT $Hw1 $Hw2 $Hw3 $Hw4 $Hcs $HtpA $HA $Hown $Hcur $Hcn']
    as %st ⟨%stp, %hs', %Hst, #Hinv, HWR, HtpAd, HPost, Hown', %Hhs, -, -, Hslots⟩
  · iframe; isplitr
    · iexact Hlg
    isplitr
    · ipureintro; exact Hab
    unfold authBkCur; iexact Hbk
  have Hhs' : hs' = [bootState, bump bootState] := by
    rcases Hhs with ⟨h0, -⟩ | ⟨-, h1⟩
    · exact absurd rfl h0
    · simpa using h1
  subst Hhs'
  ihave HWR := authWRAt_authWR stp (.on γa) P f T Wb ab BL $$ HWR
  iapply HΦ
  iexists γa, stp
  iframe Hinv HWR HtpAd HPost Hown' Hslots Hcap
  ipureintro; exact ⟨Hγ3, Hst⟩

end proof

end auth
end EtcdGrove
end Perennial

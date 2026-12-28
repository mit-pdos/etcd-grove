/-
**`NewAuthStore` over its backend's and token provider's contracts, in the mode `on γa`** (the
auth plan's E2a, 2026-10-25; `notes/decisions.md`, "E2a of the auth plan"). Lean-first (no Rocq
counterpart).

`auth.NewAuthStore.spec` (`Spec/go_etcd_io/etcd/server/v3/auth/NewAuthStore.lean`, deleted with
its axiom 2026-12-10: nothing used it) was the server's statement: over schema's real auth backend on the real backend (its tracked buckets,
`backend.rbOwn`, D22), in the mode `off`, with the apply package's contract on every backend
(`authApplyOk`); it stayed an axiom (what is missing: schema's auth write side over the backend's
tracked buckets, D22; and the admin clauses `isAuthStoreAdmin` of the store: `HasRole`,
`Authenticate`, `UserGet`, `RoleGet` and the lists). `newAuthStore_on` is the constructor's own
code, proved: `NewAuthStore(lg, be, tp, cost)` on an `AuthBackend` `be` meeting the store's backend
contracts (`authBackendOk`, the read side; `authWBackendOk`, the write side, S4; and
`CreateAuthBuckets`, one transaction), four write-back tokens `Wb` (one spent by
`CreateAuthBuckets`, two by the batch transaction's `Unlock`, one by `ForceCommit`: auth-schema-fix
F1), a token provider meeting its contract with its admin
resource (`tokenProviderOkA`, S5d), and the admin side's authority at a history `hs` (both halves of
its latest state's ghost variable), returns a store whose invariant (`authInv`) holds in the mode
`on γa`, with the admin side's write resource (`authWR`), the provider's share (`tpAdmin`), the
authority (grown by the revision's commit when the backend's state had revision `0`), and the
readers' slots of its three locks.

**The initial permission cache.** `NewAuthStore` makes the cache's map empty and refreshes it from
the transaction only after `Revision()` and `commitRevision`, which (with `refreshRangePermCache`)
take the store's invariant: the cache's lock is made with the empty map, which the invariant's
`cacheOk` (on) accepts only as the map of a recorded state with no users (no reader can observe
it: the store is not shared yet). Hence the premise that the history has such a state: the
history of a store whose buckets were created empty starts with one (the empty state).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Revision
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__setupMetricsReporter
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Int
public import Proof.go_etcd_io.etcd.server.v3.auth.TieRes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

section ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- The authority keeps a recorded state. -/
theorem authOwnF_stateAt_keep (γa : AuthNames) (hs : List AuthState) (i : Nat) (st : AuthState)
    (h : hs[i]? = some st) :
    authOwnF (GF := GF) (.on γa) hs ⊢ |==> (authOwnF (.on γa) hs ∗ authStateAt γa i st) := by
  simp only [authOwnF]
  iintro ⟨Hh, Hc⟩
  imod (authHist_stateAt_keep γa hs i st h) $$ Hh with ⟨Hh, #H⟩
  imodintro
  isplitl [Hh Hc]
  · iframe Hh Hc
  · iexact H

end ghost

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem Qp.half_add (p q : Qp) : (p + q).half = p.half + q.half := Subtype.ext (by grind)

/-- `enabledMu`'s invariant is fractional (for `sync.init_RWMutex`). -/
instance enabledP_fractional (st : Loc) (M : AuthMode) :
    Fractional (enabledP (GF := GF) st M) := by
  unfold enabledP
  exact fractional_exists_agree
    (fun (b : Bool) q => iprop(aF go!"enabled" st ↦{DFrac.own (guardQ M q)} b ∗ enabledVerdict M b ∗
      enG M q.half b))
    (fun b => ⟨fun q1 q2 => by
      rw [Qp.half_add, guardQ_add]
      constructor
      · iintro ⟨H, #Hv, Hg⟩
        icases (typedPointsto_frac_add _ _ (guardQ M q1) (guardQ M q2)).1 $$ H with ⟨H1, H2⟩
        icases (enG_split M q1.half q2.half b).1 $$ Hg with ⟨Hg1, Hg2⟩
        iframe H1 H2 Hv Hg1 Hg2
      · iintro ⟨⟨H1, #Hv, Hg1⟩, ⟨H2, -, Hg2⟩⟩
        iframe Hv
        isplitl [H1 H2]
        · iapply (typedPointsto_frac_add _ _ (guardQ M q1) (guardQ M q2)).2 $$ [$H1 $H2]
        · iapply (enG_split M q1.half q2.half b).2 $$ [$Hg1 $Hg2]⟩)
    (fun x y q1 q2 => by
      iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
      icombine H1 H2 gives %Heq
      ipureintro; exact Heq)

/-- `beMu`'s invariant is fractional. -/
instance beP_fractional (st : Loc) (R : IProp GF) (M : AuthMode) :
    Fractional (beP (GF := GF) st R M) := by
  refine ⟨fun q1 q2 => ?_⟩
  unfold beP
  constructor
  · iintro ⟨%be, %c, H, Hcl, Hv⟩
    rw [Qp.half_add]
    icases (typedPointsto_frac_add _ _ q1.half q2.half).1 $$ H with ⟨H1, H2⟩
    icases (typedPointsto_frac_add _ _ q1 q2).1 $$ Hcl with ⟨Hc1, Hc2⟩
    cases c with
    | true =>
      simp only [↓reduceIte]
      icases Hv with #Hv
      isplitl [H1 Hc1]
      · iexists be, true; simp only [↓reduceIte]; iframe H1 Hc1 Hv
      · iexists be, true; simp only [↓reduceIte]; iframe H2 Hc2 Hv
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hv with ⟨%γc, #Hv, Hc⟩
      icases (beCurM_split M q1 q2 γc).1 $$ Hc with ⟨Hb1, Hb2⟩
      isplitl [H1 Hc1 Hb1]
      · iexists be, false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe H1 Hc1; iexists γc; iframe Hv Hb1
      · iexists be, false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe H2 Hc2; iexists γc; iframe Hv Hb2
  · iintro ⟨⟨%be, %c, H1, Hc1, Hv1⟩, ⟨%be', %c', H2, Hc2, Hv2⟩⟩
    icombine H1 H2 gives %Heq
    obtain ⟨-, rfl⟩ := Heq
    icombine Hc1 Hc2 gives %Heq
    obtain ⟨-, rfl⟩ := Heq
    ihave H := (typedPointsto_frac_add _ _ q1.half q2.half).2 $$ [$H1 $H2]
    ihave Hcl := (typedPointsto_frac_add _ _ q1 q2).2 $$ [$Hc1 $Hc2]
    rw [Qp.half_add]
    iexists be, c
    iframe H Hcl
    cases c with
    | true => simp only [↓reduceIte]; iexact Hv1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hv1 with ⟨%γ1, #Hv, Hb1⟩
      icases Hv2 with ⟨%γ2, -, Hb2⟩
      iexists γ1
      iframe Hv
      iapply beCurM_merge M q1 q2 γ1 γ2 $$ [$Hb1 $Hb2]

/-- `rangePermCacheMu`'s invariant is fractional. -/
instance cacheP_fractional (st : Loc) (M : AuthMode) :
    Fractional (cacheP (GF := GF) st M) := by
  unfold cacheP
  exact fractional_exists_agree
    (fun (mp : GoMap) q => iprop(∃ Mp : GMap GoString Loc,
      aF go!"rangePermCache" st ↦{DFrac.own (guardQ M q)} mp ∗ mp ↦${DFrac.discard} Mp ∗ cacheOk M Mp ∗
        caGM M q.half mp Mp))
    (fun mp => fractional_exists_agree
      (fun (Mp : GMap GoString Loc) q => iprop(aF go!"rangePermCache" st ↦{DFrac.own (guardQ M q)} mp ∗
        mp ↦${DFrac.discard} Mp ∗ cacheOk M Mp ∗ caGM M q.half mp Mp))
      (fun Mp => ⟨fun q1 q2 => by
        rw [Qp.half_add, guardQ_add]
        constructor
        · iintro ⟨H, #Hm, #Hv, Hg⟩
          icases (typedPointsto_frac_add _ _ (guardQ M q1) (guardQ M q2)).1 $$ H with ⟨H1, H2⟩
          icases (caGM_split M q1.half q2.half mp Mp).1 $$ Hg with ⟨Hg1, Hg2⟩
          iframe H1 H2 Hm Hv Hg1 Hg2
        · iintro ⟨⟨H1, #Hm, #Hv, Hg1⟩, ⟨H2, -, -, Hg2⟩⟩
          iframe Hm Hv
          isplitl [H1 H2]
          · iapply (typedPointsto_frac_add _ _ (guardQ M q1) (guardQ M q2)).2 $$ [$H1 $H2]
          · iapply (caGM_split M q1.half q2.half mp Mp).2 $$ [$Hg1 $Hg2]⟩)
      (fun x y q1 q2 => by
        iintro ⟨⟨-, H1, -⟩, ⟨-, H2, -⟩⟩
        iapply ownMap_agree $$ [$H1 $H2]))
    (fun x y q1 q2 => by
      iintro ⟨⟨%M1, H1, -⟩, ⟨%M2, H2, -⟩⟩
      icombine H1 H2 gives %Heq
      ipureintro; exact Heq)

/-- `n` of `M ≥ n` copies of `P` (R-D2: the readers the construction hands out). -/
theorem rdSlots_take (P : IProp GF) (n M : Nat) (h : n ≤ M) :
    ([∗list] _x ∈ List.replicate M (), P) ⊢ [∗list] _x ∈ List.replicate n (), P := by
  obtain ⟨m, rfl⟩ : ∃ m, M = n + m := ⟨M - n, by omega⟩
  rw [← List.replicate_append_replicate]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H1, -⟩
  iexact H1

/-- The three read permissions allocated together by the auth store constructor. -/
abbrev storeReadSlots (n : Nat) (st : Loc) (R : IProp GF) (γa : AuthNames) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate n (),
    enabledRd st (.on γa) ∗ cacheRd st (.on γa) ∗ beRd st R (.on γa))

/-- The three locks' slot lists and `2 * n` tickets' tokens as one list of a slot of each with a
ticket (`n` abstract: the readers' bound `2 ^ 30 - 1` is never unfolded, which the kernel would
otherwise do; R-D2, 2026-11-04: with the tickets). -/
theorem slots_rd (n : Nat) (st : Loc) (R : IProp GF) (γa : AuthNames) :
    ([∗list] _x ∈ List.replicate n (),
        sync.ownRWMutex (aF go!"enabledMu" st) (enabledP st (.on γa))) ∗
      ([∗list] _x ∈ List.replicate n (),
        sync.ownRWMutex (aF go!"rangePermCacheMu" st) (cacheP st (.on γa))) ∗
      ([∗list] _x ∈ List.replicate n (), sync.ownRWMutex (aF go!"beMu" st) (beP st R (.on γa))) ∗
      ownToks γa.rdt (2 * n) ⊢
    [∗list] _x ∈ List.replicate n (),
      enabledRd st (.on γa) ∗ cacheRd st (.on γa) ∗ beRd st R (.on γa) := by
  induction n with
  | zero =>
    iintro -
    rw [List.replicate_zero]
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | succ n ih =>
    rw [List.replicate_succ, show 2 * (n + 1) = 2 * n + 2 by omega]
    iintro ⟨H1, H2, H3, Ht⟩
    icases BigSepL.bigSepL_cons.1 $$ H1 with ⟨E, H1⟩
    icases BigSepL.bigSepL_cons.1 $$ H2 with ⟨C, H2⟩
    icases BigSepL.bigSepL_cons.1 $$ H3 with ⟨B, H3⟩
    icases (ownToks_add 2 (2 * n) γa.rdt).1 $$ Ht with ⟨Ht, T⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [E C B T]
    · unfold enabledRd cacheRd beRd rdTicketM
      iframe E C B T
    iapply ih $$ [H1 H2 H3 Ht]
    iframe H1 H2 H3 Ht

/-- **The admin side's write resource at the backend `be` the store's field holds** (the auth
plan's E2i, 2026-10-26: `newAuthStore_on`'s post, so that the server's `authBeOn` can name the
backend; `authWR` forgets it, `authWRAt_authWR`). -/
def authWRAt (st : Loc) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (be : AuthBackend) (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True))
    (RbA : AuthState → AuthWr → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop((aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ authWBackendOk be M P f T Wb (RbA := RbA) (BL := BL)) ∗ T ∗
    enabledHalf st M ∗ cacheHalf st M)

theorem authWRAt_authWR (st : Loc) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (be : AuthBackend) (BL : Loc → backend.RView → IProp GF) :
    authWRAt (GF := GF) st M P f T Wb be BL ⊢ authWR st M P f T Wb (BL := BL) := by
  iintro H
  iunfold authWRAt at H
  icases H with ⟨⟨Hbe, #Hok⟩, HT, Hen, Hca⟩
  iunfold authWR
  iframe HT Hen Hca
  iexists be
  iframe Hbe Hok

/-- **`authWRAt` with the halves tied to the history `hs`** (#92 auth-on recovery, 2026-12-14): the store's
half of `be` with the backend's write contract, the write token, and `tieRes st M hs` (the flag's and the
cache's halves at the values of `hs`'s latest state). `NewAuthStore.wp_proofOnT`'s post; `authWRAt` forgets the tie
(`authWRAtT_authWRAt`). -/
def authWRAtT (st : Loc) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (be : AuthBackend) (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True))
    (RbA : AuthState → AuthWr → IProp GF := fun _ _ => iprop(True)) (hs : List AuthState) : IProp GF :=
  iprop((aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ authWBackendOk be M P f T Wb (RbA := RbA) (BL := BL)) ∗ T ∗
    tieRes st M hs)

theorem authWRAtT_authWRAt (st : Loc) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (be : AuthBackend) (BL : Loc → backend.RView → IProp GF) (RbA : AuthState → AuthWr → IProp GF)
    (hs : List AuthState) :
    authWRAtT (GF := GF) st M P f T Wb be BL RbA hs ⊢ authWRAt st M P f T Wb be BL RbA := by
  iintro H
  iunfold authWRAtT at H
  icases H with ⟨Hbe, HT, Ht⟩
  iunfold tieRes at Ht
  icases Ht with ⟨%b, %sc, Hfl, #Hev, Hca, #Hs, -⟩
  iunfold authWRAt
  iframe Hbe HT
  isplitl [Hfl]
  · iapply flagAt_enabledHalf; iframe Hfl Hev
  iapply cacheHalf_of_at $$ Hca Hs

/-- The provider's contract with its admin resource gives the invariant's. -/
theorem tokenProviderOk_of_A (tp : GoInterface) (M : AuthMode) (A : IProp GF) :
    tokenProviderOkA (GF := GF) tp M A ⊢ tokenProviderOk tp M := by
  unfold tokenProviderOkA
  iintro ⟨%ti, %Hti, #H1, #H2, #H3, #H4, #H5, #H6⟩
  iapply tokenProviderOk_of_F
  iunfold tokenProviderOkF
  iexists A, ti
  iframe #
  ipureintro; exact Hti

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

set_option maxRecDepth 16384 in
/-- **`NewAuthStore(lg, be, tp, cost)` in the mode `on γa`, the halves tied** (see the file header; #92 auth-on
recovery, 2026-12-14): `newAuthStore_on` whose write resource keeps the flag's half at the latest state's
`enabled` (read from the transaction) and the cache's at the latest state (`refreshRangePermCache`), tied to the
returned history (`authWRAtT`), so that a store constructed over a history with enabled states (a restart's)
has its apply side's tie. -/
theorem NewAuthStore.wp_proofOnT
    (h_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_commit : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_metrics : auth.authStore.setupMetricsReporter.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (lg : Loc) (ab tp : GoInterface) (cost : w64) (bi : GoInterfaceOk) (γa : AuthNames)
    (γc : AuthBkNames) (R P : IProp GF) (f : GoFunc) (T Wb A Pre Q Post : IProp GF)
    (hs : List AuthState)
    (stl : AuthState) (hlast : hs.getLast? = some stl) (hfit : permsFit stl)
    (hempty : ∃ s ∈ hs, s.users = ∅)
    -- (R-D2, 2026-11-04) the readers handed out, each with its ticket for the store's currency
    (N : Nat) (hN : N ≤ Int.toNat sync.rwmutex.actualMaxReaders)
    -- (D67 step 3b) the batch lock's read lent to the contract's hook (ledger 4ca16693ab7)
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True))
    -- (D67 lead 22) the backend's per-write right (`authWBackendOkR`'s), given for the first commit's write
    (RbA : AuthState → AuthWr → IProp GF := fun _ _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
        ⌜ab = GoInterface.ok bi⌝ ∗ authBackendOk ab R (.on γa) γc ∗
        authBkCur γa (1 : Qp).half γc ∗ authCur γc 1 ∗
        authWBackendOkR ab (.on γa) P f T Wb (RbA := RbA) (BL := BL) ∗
        (□ ∀ sta : AuthState, ⌜sta.revision = 0⌝ -∗ saveRevRb RbA (.on γa) sta) ∗
        □ ({{ T ∗ Wb }} (App (Val #(methods bi.ty go!"CreateAuthBuckets" bi.v)) (Val #()))
          {{ RET #(); T }}) ∗
        T ∗ Wb ∗ Wb ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL ∗ tokenProviderOkA tp (.on γa) A ∗ A ∗
        authOwn (.on γa) hs ∗ authStoreInit γa hs stl ∗
        -- (no-mode N3 m5a) the cap's permission for the revision's commit, needed only when the
        -- buckets' revision is `0` (a restart's buckets hold `1`: no commit)
        (∀ _h : stl.revision = 0, capNext (.on γa) hs (bump stl)) }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
        (Val #ab)) (Val #tp)) (Val #cost))
    {{ (st : GoInterface), RET #st; ∃ (stp : Loc) (hs' : List AuthState),
        ⌜st = authIface stp⌝ ∗ aF go!"tokenProvider" stp ↦□ tp ∗ authInv stp R (.on γa) ∗ authWRAtT stp (.on γa) P f T Wb ab BL RbA hs' ∗
        tpAdmin stp (.on γa) ∗ Post ∗ authOwn (.on γa) hs' ∗
        ⌜(stl.revision ≠ 0 ∧ hs' = hs) ∨ (stl.revision = 0 ∧ hs' = hs ++ [bump stl])⌝ ∗
        -- (authkv's Main, 2026-10-30) the cost field, read-only (`BcryptCost()`'s)
        (∃ c : w64, aF go!"bcryptCost" stp ↦□ c) ∗
        -- (R-D2, 2026-11-04) `N` readers, the tickets out of the construction all theirs
        authRdTotal γa N ∗
        storeReadSlots N stp R γa }} := by
  wp_start as ⟨#Hlgz, %Hab, #Hrdok, Hbk, Hcu, #HwokR, #HRb0, #HCreate, HT, Hw1, Hw2, Hw3, Hw4, Hcs, #HtpA, HA, Hown, Hcur, #Hcn⟩
  iunfold authStoreInit at Hcur
  icases Hcur with ⟨Hcur, Hrq, #Hcl, Hpub, Hrdt, Hopen, ⟨%b0, Hfe⟩, %v0, Hfc⟩
  ihave #Hwok := authWBackendOk_of_R _ (.on γa) P f T Wb (RbA := RbA) (BL := BL) $$ HwokR
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hlgz
  subst Hab
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hwok' := Hwok
  iunfold authWBackendOk at Hwok'
  icases Hwok' with ⟨%bi', %Hbi', #HBatch, #HFC, -⟩
  cases Hbi'
  (try wp_auto)
  wp_if_destruct
  · exact absurd rfl Hlg
  (try wp_auto)
  -- the cost check: out of bounds, a warning and the default cost (two paths); else nothing
  wp_join iprop(∃ c : w64, bcryptCost_ptr ↦ c ∗ lg_ptr ↦ lg ∗ ⌜sint.Z c ≤ 31⌝) with [bcryptCost lg]
    as ⟨%c, Hbc, Hlgp, %Hc31⟩
  · (try wp_auto)
    wp_apply h_Int as %f0 -
    wp_apply h_Int as %f1 -
    wp_apply h_Int as %f2 -
    (try wp_auto)
    wp_apply h_Int as %f3 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h_Warn
    · iexact Hlgz
    (try wp_auto)
    simp only [_root_.Perennial.golang_org.x.crypto.bcrypt.DefaultCost]
    (try wp_auto)
    wp_join_done
    iexists _; iframe; ipureintro; word
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_apply h_Int as %f0 -
      wp_apply h_Int as %f1 -
      wp_apply h_Int as %f2 -
      (try wp_auto)
      wp_apply h_Int as %f3 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply h_Warn
      · iexact Hlgz
      (try wp_auto)
      simp only [_root_.Perennial.golang_org.x.crypto.bcrypt.DefaultCost]
      (try wp_auto)
      wp_join_done
      iexists _; iframe; ipureintro; word
    · (try wp_auto)
      wp_join_done
      iexists _; iframe; ipureintro; word
  -- `CreateAuthBuckets()`, one transaction
  wp_bind (App (Val #(methods bi.ty go!"CreateAuthBuckets" bi.v)) (Val #()))
  iapply HCreate $$ [$HT $Hw1]
  inext
  iintro HT
  (try wp_auto)
  -- `tx := be.BatchTx()`, locked: the latest state
  wp_apply HBatch as %tx Htx
  iunfold authBatchTxOk at Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLk⟩
  subst Hti
  ihave #HLk' := HLk
  iunfold authBatchTxLk at HLk'
  icases HLk' with ⟨#HLock, #HRd, -, -, -, -, -, -, #HUnlock, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs %Pre %Q %Post [$Hcs $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  have Hst0 : st0 = stl := by
    simp only [histLast] at Hl0; rw [hlast] at Hl0; cases Hl0; rfl
  subst Hst0
  ihave #HRd' := HRd $$ %Post
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨#HUG, #HUR, #HRE, #HRR, #HAll⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeReadAuthEnabled" ti.v)) (Val #()))
  iapply HRE $$ %st0 HL
  inext
  iintro %b ⟨HL, %Hb⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeReadAuthRevision" ti.v)) (Val #()))
  iapply HRR $$ %st0 HL
  inext
  iintro %x ⟨HL, %Hx⟩
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := Loc) go.string
    (go.GoType.PointerType unifiedRangePermissions.ty)) as %mp HM
  (try wp_auto)
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨Hst, %Hstnn⟩
  iStructNamed Hst
  -- the latest state and an empty one are recorded
  have hidx : hs[hs.length - 1]? = some st0 := by rw [← List.getLast?_eq_getElem?]; exact hlast
  imod (authOwnF_stateAt_keep γa hs _ st0 hidx) $$ Hown with ⟨Hown, #Hst0⟩
  obtain ⟨se, hse, hseu⟩ := hempty
  obtain ⟨ie, hie⟩ := List.mem_iff_getElem?.1 hse
  imod (authOwnF_stateAt_keep γa hs ie se hie) $$ Hown with ⟨Hown, #Hse⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, hs[0]? = some s0 := by
    cases hs with
    | nil => cases hlast
    | cons x xs => exact ⟨x, rfl⟩
  imod (authOwnF_stateAt_keep γa hs 0 s0 hs0) $$ Hown with ⟨Hown, #Hs0⟩
  -- the three locks' guards
  ihave ⟨Hbe1, Hbe2⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ be
  ihave ⟨Hen1, Hen2⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ enabled
  -- (R-D2, 2026-11-04) the readers' tickets minted, the authority discarded at their count, and
  -- the currency's invariant, live with no reader in, at a quarter of the backend's name (`beP` the
  -- other quarter of the store's half)
  imod (ownTokAuth_add (2 * N) γa.rdt 0) $$ Hrdt with ⟨Hrdt, Htks⟩
  rw [Nat.zero_add]
  imod (update_into_persistently (P := ownTokAuthDfrac (GF := GF) γa.rdt (DFrac.own 1) (2 * N)))
    $$ Hrdt with #Hrdt
  imod (ownToks_0 γa.rdt) with Htk0
  icases (authBkCur_split_half γa (1 : Qp).half γc).1 $$ Hbk with ⟨Hbk, HbkI⟩
  -- (#102 item 6) the store open: half in the currency's invariant, half in `beMu`'s guard
  ihave Hopen : authOpenAt (GF := GF) γa ((1 : Qp).half + (1 : Qp).half) $$ [Hopen]
  · rw [Qp.half_add_half]; unfold authOpenAt; iexact Hopen
  icases (authOpenAt_split γa _ _).1 $$ Hopen with ⟨HopI, HopG⟩
  imod inv_alloc curN ⊤ (curInv (GF := GF) γa) $$ [Htk0 HbkI Hcu HopI] with #Hci
  · inext
    iunfold curInv
    iexists (2 * N), 0, γc
    iframe Hrdt Htk0 HbkI
    isplitr
    · rw [List.replicate_zero]; iapply BigSepL.bigSepL_nil.2; itrivial
    isplitr
    · ileft; ipureintro; rfl
    ileft; rw [curFrac_0]; iframe Hcu HopI
  ihave #Hci' : authCurInv (GF := GF) γa $$ []
  · iunfold authCurInv; iexact Hci
  imod (sync.init_RWMutex (beP «$r0_ptr» R (.on γa)) (aF go!"beMu" «$r0_ptr») (E := ⊤))
    $$ [Hbe1 Hbk closed HopG] beMu with HbeS
  · ihave #Hrdok' := beOkM_of_ok _ _ _ _ $$ Hrdok
    inext; iunfold beP; iexists _, false; iframe Hbe1 closed; simp only [Bool.false_eq_true, ↓reduceIte]
    iexists γc; iframe Hrdok'; simp only [beCurM]; iframe Hbk HopG Hci'
  -- (E3h) the field's ghost variable at the flag read: half the guard's, a quarter the admin
  -- side's, a quarter the store's freshness
  imod (ghostVar_update b γa.fen b0) $$ Hfe with Hfe
  icases (ghostVar_split_half γa.fen 1 b).1 $$ Hfe with ⟨HfeG, Hfe2⟩
  icases (ghostVar_split_half γa.fen (1 : Qp).half b).1 $$ Hfe2 with ⟨HfeA, HfeI⟩
  imod (sync.init_RWMutex (enabledP «$r0_ptr» (.on γa)) (aF go!"enabledMu" «$r0_ptr») (E := ⊤))
    $$ [Hen1 HfeG] enabledMu with HenS
  · inext; iunfold enabledP; iexists _; simp only [guardQ]; iframe Hen1
    isplitl []
    · iunfold enabledVerdict; iexists _, st0; iframe Hst0; ipureintro; exact Hb
    · iunfold enG; iexact HfeG
  ihave ⟨Hca1, Hca2⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ rangePermCache
  imod ownMap_persist mp _ ∅ $$ HM with #HM
  ihave #Hof : (cacheOf (GF := GF) se ∅) $$ []
  · iunfold cacheOf
    isplitr
    · ipureintro; intro u; simp [hseu]
    · iapply BigSepM.bigSepM_empty.2; itrivial
  -- (E3h) the cache's ghost variable at the empty map of the empty state: half the guard's, a
  -- quarter the admin side's, a quarter the store's freshness
  imod (ghostVar_update (mp, ie) γa.fca v0) $$ Hfc with Hfc
  icases (ghostVar_split_half γa.fca 1 (mp, ie)).1 $$ Hfc with ⟨HfcG, Hfc2⟩
  icases (ghostVar_split_half γa.fca (1 : Qp).half (mp, ie)).1 $$ Hfc2 with ⟨HfcA, HfcI⟩
  imod (sync.init_RWMutex (cacheP «$r0_ptr» (.on γa)) (aF go!"rangePermCacheMu" «$r0_ptr»)
    (E := ⊤)) $$ [Hca1 HfcG] rangePermCacheMu with HcaS
  · inext; iunfold cacheP; iexists mp, ∅; simp only [guardQ]; iframe Hca1 HM
    isplitl []
    · iunfold cacheOk; iexists ie, se; iframe Hse
      isplitr
      · ipureintro; intro u; simp [hseu]
      · iapply BigSepM.bigSepM_empty.2; itrivial
    iunfold caGM; iexists ie, se; iframe HfcG Hse Hof
  ihave Hca : (cacheHalf (GF := GF) «$r0_ptr» (.on γa)) $$ [Hca2 HfcA]
  · iunfold cacheHalf; iexists se
    isplitl [Hca2 HfcA]
    · rw [cacheAt_ne_off _ _ _ rfl]; iexists mp, ∅; iframe Hca2 HM Hof
      iunfold caA; iexists ie, se; iframe HfcA Hse; ipureintro; rfl
    · iunfold authSnap; iexists ie; iexact Hse
  ihave ⟨HbeS, #Gbe⟩ := sync.ownRWMutex_slots_guard _ _ $$ HbeS
  ihave ⟨HenS, #Gen⟩ := sync.ownRWMutex_slots_guard _ _ $$ HenS
  ihave ⟨HcaS, #Gca⟩ := sync.ownRWMutex_slots_guard _ _ $$ HcaS
  ipersist lg
  ipersist tokenProvider
  ipersist bcryptCost
  -- the revision's invariant
  imod inv_alloc (nroot.@"authRev") ⊤ (revInv (GF := GF) «$r0_ptr» (.on γa)) $$ [revision Hcur Hrq Hpub HfeI HfcI]
    with #Hrev
  · inext; iunfold revInv; iexists x; iframe revision
    isplitl []
    · iunfold revisionVerdict; iexists _, st0; iframe Hst0; ipureintro; exact Hx
    isplitl [Hcur Hrq]
    · iunfold revCur; iexists st0; iframe Hcur; isplitr
      · ipureintro; exact Hx
      · iexists hs; iframe Hrq Hcl
    · -- (E3h) nothing published yet: the published index `0`, the latest state's revision
      iunfold revFresh
      iexists 0
      iframe Hpub
      isplitl []
      · iexists s0; iexact Hs0
      isplitl []
      · iexists _, st0; iframe Hst0; ipureintro; exact ⟨Nat.zero_le _, Hx⟩
      isplitl [HfeI]
      · iexists b
        iframe HfeI
        iexists _, st0; iframe Hst0; ipureintro; exact ⟨Nat.zero_le _, Hb⟩
      iexists (mp, ie)
      iframe HfcI
      iexists se, ie, se; iframe Hse; ipureintro; exact ⟨Nat.zero_le _, rfl⟩
  ihave #Hinv : authInv (GF := GF) «$r0_ptr» R (.on γa) $$ []
  · iunfold authInv
    iframe Hrev Gbe Gen Gca
    isplitr
    · ipureintro; exact Hstnn
    isplitr
    · iexists lg; iframe lg; iexact Hlgz
    isplitr
    · iexists tp; iframe tokenProvider
      iapply tokenProviderOk_of_A $$ HtpA
    iexists _; iframe bcryptCost; ipureintro; exact Hc31
  -- `if enabled { as.tokenProvider.enable() }`: the provider's admin resource kept
  ihave #HtpA' := HtpA
  iunfold tokenProviderOkA at HtpA'
  icases HtpA' with ⟨%tpi, %Htpi, -, #HEnable, -, -, -, -⟩
  subst Htpi
  (try wp_auto)
  wp_join with [HA «as»]
  · (try wp_auto)
    wp_bind (App (Val #(methods tpi.ty go!"enable" tpi.v)) (Val #()))
    iapply HEnable $$ HA
    inext
    iintro HA
    (try wp_auto)
    wp_join_done
  -- `if as.Revision() == 0 { as.commitRevision(tx) }`: the latest state's revision
  ihave %Hpk := authOwnF_last_permKeysOk (.on γa) hs $$ Hown
  icases (authOwnF_split (.on γa) hs).1 $$ Hown with ⟨Hown, Hsh⟩
  wp_apply (h_Revision «$r0_ptr» R (.on γa) (some hs)) $$ [Hown] as %xr ⟨Hown, -, %Hxr⟩
  · iframe #; simp only [authOwnOpt_some]; iexact Hown
  iunfold authOwnOpt at Hown
  ihave Hown := (authOwnF_split (.on γa) hs).2 $$ [Hown Hsh]
  · iframe Hown Hsh
  have hxr : uint.nat xr = st0.revision := Hxr hs st0 rfl Hl0 (by simp)
  (try wp_auto)
  wp_join iprop(∃ (sta : AuthState) (hs' : List AuthState), tx_ptr ↦ GoInterface.ok ti ∗
      as_ptr ↦ «$r0_ptr» ∗ Lk sta Post ∗ authOwnF (.on γa) hs' ∗
      ⌜hs'.getLast? = some sta ∧ permsFit sta ∧
        ((st0.revision ≠ 0 ∧ hs' = hs) ∨ (st0.revision = 0 ∧ hs' = hs ++ [bump st0])) ∧
        sta.enabled = st0.enabled⌝)
    with [HL Hown tx «as»] as ⟨%sta, %hs', tx, «as», HL, Hown, %Hsta⟩
  · -- revision `0` (the buckets were empty): the first revision committed
    have h0 : st0.revision = 0 := by rw [← hxr]; rfl
    ihave #Hcn0 := Hcn $$ %h0
    (try wp_auto)
    ihave #HRbc := HRb0 $$ %st0 %h0
    wp_apply (h_commit «$r0_ptr» R (.on γa) P f T Wb ti Lk Sw st0 Post hs st0 BL RbA) $$ [HL Hown]
      as ⟨%rev, %Hrev, HL, Hown⟩
    · iframe #; iframe
      ipureintro
      refine ⟨Hl0, rfl, by omega, fun _ _ => Hpk st0 Hl0 rfl (by simp), fun h => by cases h⟩
    (try wp_auto)
    (try wp_join_done)
    simp only [revAfter] at Hrev
    iexists { st0 with revision := rev }, hs ++ [bump st0]
    iframe
    ipureintro
    refine ⟨?_, hfit, Or.inr ⟨h0, rfl⟩, rfl⟩
    rw [List.getLast?_append, List.getLast?_singleton]
    simp [bump, Hrev]
  · -- else nothing
    have hn0 : st0.revision ≠ 0 := by
      intro h0
      apply Hif
      have : uint.nat xr = 0 := by rw [hxr, h0]
      word
    (try wp_auto)
    (try wp_join_done)
    iexists st0, hs
    iframe
    ipureintro
    exact ⟨hlast, hfit, Or.inl ⟨hn0, rfl⟩, rfl⟩
  -- `setupMetricsReporter()`
  wp_apply (h_metrics «$r0_ptr»)
  (try wp_auto)
  -- `refreshRangePermCache(tx)` from the transaction's state, the latest
  imod (authSnapF_of_last (.on γa) hs' sta Hsta.1) $$ Hown with ⟨Hown, #Hsnap⟩
  wp_bind (App (Val («$r0_ptr» @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
    (Val #(GoInterface.ok ti)))
  icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
  iapply (h_refresh «$r0_ptr» R (.on γa) ti (fun x => Lk x Post) sta hs') $$ [HL Hca Hown]
  · iframe Hpkg Hinv Hca Hsnap Hown
    isplitr
    · iapply HRd
    isplitl [HL]
    · iexact HL
    ipureintro; exact ⟨Hsta.2.1, fun _ _ => Hsta.1⟩
  inext
  iintro ⟨HL, Hca, Hown⟩
  icombine Hown HshR as Hown
  ihave Hown := (authOwnF_split _ _).2 $$ Hown
  (try wp_auto)
  -- `tx.Unlock()`, `be.ForceCommit()`
  wp_bind (App (Val #(methods ti.ty go!"Unlock" ti.v)) (Val #()))
  iapply HUnlock $$ %sta %Post %hs' [$HL $Hsw $Hown $Hw2 $Hw3]
  · ipureintro; exact Hsta.1
  inext
  iintro ⟨HPost, HT, Hown⟩
  (try wp_auto)
  wp_bind (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #()))
  iapply HFC $$ [$HT $Hw4]
  inext
  iintro HT
  (try wp_auto)
  iapply HΦ
  iexists «$r0_ptr», hs'
  isplitr
  · ipureintro; rfl
  iframe tokenProvider Hinv HPost Hown
  isplitl [Hbe2 HT Hen2 HfeA Hca]
  · iunfold authWRAtT
    iframe HT
    isplitl [Hbe2]
    · iframe Hbe2 Hwok
    -- (#92 auth-on recovery) the halves tied to the returned history: the flag at the latest state's
    -- `enabled`, the cache at the latest state
    iunfold tieRes
    iexists b, sta
    iframe Hca Hsnap
    isplitl [Hen2 HfeA]
    · rw [flagAt_ne_off _ _ _ rfl]; iframe Hen2; iunfold enG; iexact HfeA
    isplitr
    · iunfold enabledVerdict; iexists _, st0; iframe Hst0; ipureintro; exact Hb
    ipureintro
    simp only [latestTie]
    intro stl hl
    rw [Hsta.1] at hl
    cases hl
    exact ⟨by rw [Hsta.2.2.2]; exact Hb, fun _ => rfl, rfl⟩
  isplitl [HA]
  · rw [tpAdmin_ne_off _ _ rfl]; iexists (GoInterface.ok tpi), A; iframe tokenProvider HtpA HA
  isplitr
  · ipureintro; exact Hsta.2.2.1
  isplitr
  · iexists _; iexact bcryptCost
  isplitr
  · iunfold authRdTotal; iframe Hrdt Hci'
  iapply (slots_rd N «$r0_ptr» R γa) $$ [HenS HcaS HbeS Htks]
  ihave HenS := rdSlots_take _ N _ hN $$ HenS
  ihave HcaS := rdSlots_take _ N _ hN $$ HcaS
  ihave HbeS := rdSlots_take _ N _ hN $$ HbeS
  iframe HenS HcaS HbeS Htks

set_option maxRecDepth 16384 in
/-- **`NewAuthStore(lg, be, tp, cost)` in the mode `on γa`** (see the file header): `NewAuthStore.wp_proofOnT` with
the tie forgotten (`authWRAtT_authWRAt`). -/
theorem newAuthStore_on
    (h_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_commit : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_metrics : auth.authStore.setupMetricsReporter.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (lg : Loc) (ab tp : GoInterface) (cost : w64) (bi : GoInterfaceOk) (γa : AuthNames)
    (γc : AuthBkNames) (R P : IProp GF) (f : GoFunc) (T Wb A Pre Q Post : IProp GF)
    (hs : List AuthState)
    (stl : AuthState) (hlast : hs.getLast? = some stl) (hfit : permsFit stl)
    (hempty : ∃ s ∈ hs, s.users = ∅)
    -- (R-D2, 2026-11-04) the readers handed out, each with its ticket for the store's currency
    (N : Nat) (hN : N ≤ Int.toNat sync.rwmutex.actualMaxReaders)
    -- (D67 step 3b) the batch lock's read lent to the contract's hook (ledger 4ca16693ab7)
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True))
    -- (D67 lead 22) the backend's per-write right (`authWBackendOkR`'s), given for the first commit's write
    (RbA : AuthState → AuthWr → IProp GF := fun _ _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
        ⌜ab = GoInterface.ok bi⌝ ∗ authBackendOk ab R (.on γa) γc ∗
        authBkCur γa (1 : Qp).half γc ∗ authCur γc 1 ∗
        authWBackendOkR ab (.on γa) P f T Wb (RbA := RbA) (BL := BL) ∗
        (□ ∀ sta : AuthState, ⌜sta.revision = 0⌝ -∗ saveRevRb RbA (.on γa) sta) ∗
        □ ({{ T ∗ Wb }} (App (Val #(methods bi.ty go!"CreateAuthBuckets" bi.v)) (Val #()))
          {{ RET #(); T }}) ∗
        T ∗ Wb ∗ Wb ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL ∗ tokenProviderOkA tp (.on γa) A ∗ A ∗
        authOwn (.on γa) hs ∗ authStoreInit γa hs stl ∗
        (∀ _h : stl.revision = 0, capNext (.on γa) hs (bump stl)) }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
        (Val #ab)) (Val #tp)) (Val #cost))
    {{ (st : GoInterface), RET #st; ∃ (stp : Loc) (hs' : List AuthState),
        ⌜st = authIface stp⌝ ∗ authInv stp R (.on γa) ∗ authWRAt stp (.on γa) P f T Wb ab BL RbA ∗
        tpAdmin stp (.on γa) ∗ Post ∗ authOwn (.on γa) hs' ∗
        ⌜(stl.revision ≠ 0 ∧ hs' = hs) ∨ (stl.revision = 0 ∧ hs' = hs ++ [bump stl])⌝ ∗
        (∃ c : w64, aF go!"bcryptCost" stp ↦□ c) ∗
        authRdTotal γa N ∗
        storeReadSlots N stp R γa }} := by
  iintro %Φ Hpre HΦ
  iapply (NewAuthStore.wp_proofOnT h_Warn h_Int h_Revision h_commit h_metrics h_refresh lg ab tp cost bi γa γc R P f
    T Wb A Pre Q Post hs stl hlast hfit hempty N hN BL RbA) $$ Hpre
  iintro !> %st ⟨%stp, %hs', %Hst, -, #Hinv, HWR, Hrest⟩
  iapply HΦ
  iexists stp, hs'
  iframe Hinv Hrest
  isplitr
  · ipureintro; exact Hst
  iapply authWRAtT_authWRAt $$ HWR

end proof

end auth
end EtcdGrove
end Perennial

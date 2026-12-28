/- Lean-first (no Rocq counterpart).

**The auth store's boot authorities at a restart's history** (#92 auth-on recovery, 2026-12-14): the
history a restart's auth buckets can record (`authRestartHist`, pure), the boot authorities advanced to
it (`authBoot_givenHist`, zeldovich-codex-1's), and its fuel from no receipts (`authFuel_restart`).
`authStoreKitH` (`etcdserver/AuthSrvRestart.lean`) takes them.

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Boot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

/-- **A history a restart's auth buckets can record, ending at `st`**: past the first start's
(`[bootState, bump bootState]` a prefix), every state's permission keys well formed, the latest state's
permissions fitting, its revision not `0` (`NewAuthStore` commits nothing, so no `capNext`), and fueled
from no receipt (`fuelOk hs 0`: its revision at most a base `≤ 2 ^ 61` plus one, the image's admin
entries). -/
def authRestartHist (hs : List AuthState) (st : AuthState) : Prop :=
  [bootState, bump bootState] <+: hs ∧ hs.getLast? = some st ∧ (∀ x ∈ hs, permKeysOk x) ∧
    permsFit st ∧ st.revision ≠ 0 ∧ fuelOk hs 0

/-- The first start's history is a restart history (a restart over the buckets a first start leaves). -/
theorem authRestartHist_boot : authRestartHist [bootState, bump bootState] (bump bootState) := by
  refine ⟨List.prefix_rfl, rfl, ?_, ?_, by simp [bump], 0, by omega, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hx
    rcases hx with rfl | rfl
    · exact bootState_permKeysOk
    · exact permKeysOk_bump _ bootState_permKeysOk
  · intro u roles h; simp [bump, bootState] at h
  · intro x hx
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hx
    subst hx
    exact ⟨by simp [bump, bootState], authSmall_bump _ bootState_small⟩

/-- A restart history holds a state with no user (the boot state), what `newAuthStore_on` takes. -/
theorem authRestartHist_empty {hs : List AuthState} {st : AuthState} (h : authRestartHist hs st) :
    ∃ s ∈ hs, s.users = ∅ :=
  ⟨bootState, h.1.subset (List.mem_cons_self), rfl⟩

section ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- Advance the fresh member's history and its cap together before dividing ownership
between the constructor, the store and the backend lock. Publication starts at zero
because readers of this incarnation have yet to see the recovered state. -/
theorem authBoot_givenHist (γa : AuthNames) (hs : List AuthState) (st : AuthState)
    (hp : [bootState, bump bootState] <+: hs) (hl : hs.getLast? = some st)
    (hk : ∀ x ∈ hs, permKeysOk x) :
    authBootFresh (GF := GF) γa ⊢ |==> (
      authOwn (.on γa) hs ∗ authStoreInit γa hs st ∗
      authLockI (.on γa) st ∗ capAuth γa hs ∗
      (∃ γ0 : AuthBkNames, ghostVar γa.bk 1 γ0) ∗ authSucc γa ∗
      authPubQ γa (1 : Qp).half 0) := by
  unfold authBootFresh
  iintro ⟨Hh, Hc, Hp, He, Hk, Hcap, Hbk, Hsucc, Hrt, Ho⟩
  imod (monoListAuthOwn_update (γ := γa.hist) (l := [bootState]) hs
    ((List.prefix_append [bootState] [bump bootState]).trans hp)) $$ Hh with ⟨Hh, -⟩
  imod (ghostVar_update st γa.cur bootState) $$ Hc with Hc
  imod capAuth_update γa hs hp $$ Hcap with Hcap
  icases (authHist_full γa hs).1 $$ Hh with ⟨Hh, Hq⟩
  icases (ghostVar_split_half γa.cur 1 st).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases capAuth_lb γa hs $$ Hcap with ⟨Hcap, #Hcl⟩
  ihave HF : authOwnF (.on γa) hs $$ [Hh Hc1]
  · simp only [authOwnF, authHist, authCurHalf]
    isplitl [Hh]
    · iframe Hh; ipureintro; exact hk
    iexists st; iframe Hc1; ipureintro; exact hl
  icases authOwnF_lockI_split (.on γa) hs st hl $$ HF with ⟨Hown, HI⟩
  icases authPubAuth_halves γa 0 $$ Hp with ⟨Hp, Hp'⟩
  imodintro
  iunfold authSucc
  iframe Hown HI Hcap Hbk Hsucc Hp'
  iunfold authStoreInit
  iunfold authCurHalf
  iframe Hc2 Hp Hq Hrt Hcl Ho
  isplitl [He]
  · iexists false; iframe He
  iexists ((null : Loc), 0); iframe Hk

end ghost

section fuel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The admin side's fuel at a restart history**, from no receipt. -/
theorem authFuel_restart (hs : List AuthState) (st : AuthState) (h : authRestartHist hs st) :
    ⊢ |==> authFuel (GF := GF) hs := by
  imod (receipt_zero (GF := GF)) with H
  imodintro
  iunfold authFuel
  iexists 0
  iframe H
  ipureintro
  exact h.2.2.2.2.2

end fuel

end auth
end EtcdGrove
end Perennial

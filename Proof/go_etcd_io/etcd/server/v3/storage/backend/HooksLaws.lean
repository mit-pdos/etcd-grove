/-
**The constructor's hooks premise, for clients** (mvccfull's F1 repair round 2, 2026-11-10): what a
client of `backend.New` with no hooks used to get by unfolding `hooksOk` and `hooksSpec`
(`examples/mvccfull`'s `runner.openBackend`). In a module of its own, so that adding it leaves the
backend's other modules (and their importers) as they were.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
open Iris Iris.BI Iris.ProofMode
set_option maxHeartbeats 840000
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- I-B, I-F. A released batch retains the identical physical mutex. Both directions
are needed because the old timer may release the same lock after promotion. -/
theorem sync.isMutex_convert [sync.Assumptions] (m : Loc) (P Q : IProp GF) :
    (∃ γm, sync.isMutex γm m P) -∗ □ (P -∗ Q) -∗ □ (Q -∗ P) -∗ (∃ γm, sync.isMutex γm m Q) := by
  simp only [sync.isMutex_unseal, sync.isMutexDef, isLock_unseal, isLockDef, named]
  iintro #H #Hp #Hq
  iapply inv_iff $$ H
  inext; imodintro
  unfold lockInv
  isplit
  · iintro ⟨%v, Hv, Hx⟩
    iexists v; iframe Hv
    by_cases h : v = W32 0
    · rw [ite_eq_left h, ite_eq_left h]; icases Hx with ⟨Hy, Hx⟩
      iframe Hy; iapply Hp $$ Hx
    · rw [ite_eq_right h, ite_eq_right h]; itrivial
  · iintro ⟨%v, Hv, Hx⟩
    iexists v; iframe Hv
    by_cases h : v = W32 0
    · rw [ite_eq_left h, ite_eq_left h]; icases Hx with ⟨Hy, Hx⟩
      iframe Hy; iapply Hq $$ Hx
    · rw [ite_eq_right h, ite_eq_right h]; itrivial

namespace EtcdGrove.backend

open go_etcd_io.etcd.server.v3.storage.backend
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
/-- I-B, I-F. The free lock at its whole batch, including empty buckets. -/
def batchFreeG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop((∃ (st : BSess) (db : Loc), batchPhys γ P b t db st ∗ batchGhostAt γ P st true ∗ ⌜freeOk P st⌝ ∗
    (G st.S ∗ W ∗ Pk ∗ Pr (rbData P st.S))) ∨
    bStopped γ)

/-- I-B, I-F. Each precommit preserves the guard on the actual writer contents. -/
def hooksSpecHG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop((⌜h = GoInterface.nil⌝ ∗ □ (Pk -∗ Pkh ∗ Sv) ∗ □ (∀ S : Data, Hk S)) ∨
    ∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ G st.S ∗ batchLocked γ P b st ∗ Pk ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, G st'.S ∗ batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }})

/-- I-B, I-F. Before the writer is released, the mutex and hook both see the same guard.
The commit owner, hook certificate, and filtered rest resource stay fixed. -/
def isBackendSG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∃ (t rt tm db lg : Loc) (h : GoInterface),
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗
    rtmuOf (baseOf rt) ↦□ tm ∗ hooksSpecHG G γ P Pk Pkh Sv b t h Pr Hk ∗ □ (Sv -∗ Pkh -∗ Pk) ∗
    (∃ γm, sync.isMutex γm (muOf t) (batchFreeG G γ P W Pk b t Pr)) ∗
    sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    (∃ γm, sync.isMutex γm (cmuOf b) (cacheRes γ P b)) ∗ cacheInv γ ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗
    isDB db γ.db ∗ ⌜P.Wf⌝ ∗
    (∃ path : GoString, bDBAt γ db path ∗ dbFile db γ.db path) ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    hkcLaw γ P W Pk ∗
    (∃ md : BMode hlc GF, cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf))


/-- I-F. After release both the hook and the batch mutex satisfy the ordinary contract. -/
theorem isBackendSG_release (G : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : Data → IProp GF) (Hk : Data → IProp GF) :
    isBackendSG G γ P W Pk Pkh Sv b Pr Hk -∗ □ (∀ S, G S) -∗
    isBackendS γ P W Pk Pkh Sv b Pr Hk := by
  unfold isBackendSG isBackendS
  iintro #Hb #Hg
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12,
    #H13, #H14, #H15, #H16, #H17, #H18, %H19, #H20, %H21, #Hhkc, #H22⟩
  iintro !>
  iexists t, rt, tm, db, lg, h
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H10 H12 H13 H14 H15 H16 H17 H18 H20 Hhkc H22
  isplitr
  · unfold hooksSpecHG hooksSpecH
    icases H9 with (Hnil | ⟨%ho, %Hho, #Hh⟩)
    · ileft; iexact Hnil
    iright; iexists ho; isplitr; · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> Hpre HΦ
    iapply Hh $$ %st %stop %m %u [Hpre]
    · iframe Hpre; iapply Hg $$ %st.S
    iintro !> ⟨%st', -, Hpost⟩
    iapply HΦ; iexists st'; iexact Hpost
  isplitr
  · iapply sync.isMutex_convert $$ H11
    unfold batchFreeG batchFree
    · iintro !> (⟨%st, %db, B, C, D, -, H⟩ | H)
      · ileft; iexists st, db; iframe B C D H
      · iright; iexact H
    · unfold batchFreeG batchFree; iintro !> (⟨%st, %db, B, C, D, H⟩ | H)
      · ileft; iexists st, db; iframe B C D H; iapply Hg $$ %st.S
      · iright; iexact H
  isplitr; · ipureintro; exact H19
  ipureintro; exact H21

end EtcdGrove.backend
end Perennial

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section hooks
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **No hooks meet the constructor's premise** (`BackendConfig.Hooks` nil, as
`DefaultBackendConfig` leaves it), at any parameters, write and commit resources. -/
theorem hooksOk_nil (P : BParams) (W Pk : BNames → IProp GF) :
    ⊢ hooksOk (GF := GF) P W Pk GoInterface.nil := by
  iunfold hooksOk
  iintro !> %γ %b %t _ _
  iunfold hooksSpec
  ileft
  isplitr
  · ipureintro; rfl
  iintro !> %_
  itrivial

end hooks

end backend
end EtcdGrove
end Perennial

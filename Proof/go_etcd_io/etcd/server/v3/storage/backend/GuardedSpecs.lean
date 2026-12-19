/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Guarded backend invariants, stop protocol, and operation specs** (`isBackendG G`,
`isStopChansMG G`, `commitReqG G`, `commitReqDG G`, and `specG` twins for every backend operation
exercised on the fresh opening path from `OpenBackend` through `CreateMetaBucket`, `SizeInUse`,
`Validate`, background `backend.run`, and pre-`Finalize` `Close` to release at `Finalize`).
* Zero edits to `InvBackend.lean`, `InvStop.lean`, `HooksLaws.lean`, or any existing `Spec/` file.
* When `□ (∀ S, G S)` holds (in particular at `G := fun _ => True`, or upon release at `Finalize`
  via `OpenGate.openingGate_release`), `isBackendSG G`, `isBackendG G`, `commitReqG G`, `commitReqDG G`,
  `isStopChansAtMG G`, and `isStopChansMG G` are bidirectionally equivalent to their ordinary unguarded
  counterparts (`isBackendS`, `isBackend`, `commitReq`, `commitReqD`, `isStopChansAtM`, `isStopChansM`).
Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.KeepOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.HooksLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BeginCtx
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DelKeys
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RtBare
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section guardedCore
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

namespace backend

instance hooksSpecHG_persistent (G : Data → IProp GF)
    (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface)
    (Pr Hk : Data → IProp GF) : Persistent (hooksSpecHG (hlc := hlc) G γ P Pk Pkh Sv b t h Pr Hk) := by
  unfold hooksSpecHG; infer_instance

instance isBackendSG_persistent (G : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr Hk : Data → IProp GF) : Persistent (isBackendSG (hlc := hlc) G γ P W Pk Pkh Sv b Pr Hk) := by
  unfold isBackendSG; infer_instance

/-- I-B, I-F. **Guarded backend handle** (existential wrapper over `isBackendSG G`, twin of `isBackend`). -/
def isBackendG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ (Pkh Sv : IProp GF) (Hk : Data → IProp GF), isBackendSG G γ P W Pk Pkh Sv b Pr Hk)

instance isBackendG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isBackendG G γ P W Pk b Pr) := by
  unfold isBackendG isBackendSG; infer_instance

/-- `isBackendSG G` implies `isBackendG G`. -/
theorem isBackendSG_isBackendG (G : Data → IProp GF) (γ : BNames) (P : BParams)
    (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    {Hk : Data → IProp GF} :
    isBackendSG (hlc := hlc) (GF := GF) G γ P W Pk Pkh Sv b Pr Hk ⊢ isBackendG G γ P W Pk b Pr := by
  iintro #Hb
  unfold isBackendG
  iexists Pkh, Sv, Hk
  iexact Hb

/-- `isBackendG G` unpacks to some named `isBackendSG G`. -/
theorem isBackendG_S (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢
      ∃ (Pkh Sv : IProp GF) (Hk : Data → IProp GF), isBackendSG G γ P W Pk Pkh Sv b Pr Hk :=
  .rfl

/-- Reverse direction of `isBackendSG_release`: when `□ (∀ S, G S)` holds, an ordinary `isBackendS`
satisfies `isBackendSG G` (needed for two-way `inv_iff` on `stopInvG` and for specializing `wp_proofG`
at `G := fun _ => True`). -/
theorem isBackendSG_intro (G : Data → IProp GF) (γ : BNames) (P : BParams)
    (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    isBackendS (hlc := hlc) (GF := GF) γ P W Pk Pkh Sv b Pr Hk -∗ □ (∀ S, G S) -∗
    isBackendSG G γ P W Pk Pkh Sv b Pr Hk := by
  unfold isBackendS isBackendSG
  iintro #Hb #Hg
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12,
    #H13, #H14, #H15, #H16, #H17, #H18, %H19, #H20, %H21, #Hhkc, #H22⟩
  iintro !>
  iexists t, rt, tm, db, lg, h
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H10 H12 H13 H14 H15 H16 H17 H18 H20 Hhkc H22
  isplitr
  · unfold hooksSpecH hooksSpecHG
    icases H9 with (Hnil | ⟨%ho, %Hho, #Hh⟩)
    · ileft; iexact Hnil
    iright; iexists ho; isplitr; · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> ⟨-, Hpre⟩ HΦ
    iapply Hh $$ %st %stop %m %u Hpre
    iintro !> ⟨%st', Hpost⟩
    iapply HΦ; iexists st'; iframe Hpost; iapply Hg $$ %st'.S
  isplitr
  · iapply sync.isMutex_convert_at $$ H11
    · unfold batchFree batchFreeG
      iintro !> (⟨%st, %db0, B, C, D, H⟩ | H)
      · ileft; iexists st, db0; iframe B C D H; iapply Hg $$ %st.S
      · iright; iexact H
    · unfold batchFreeG batchFree
      iintro !> (⟨%st, %db0, B, C, D, -, H⟩ | H)
      · ileft; iexists st, db0; iframe B C D H
      · iright; iexact H
  isplitr; · ipureintro; exact H19
  ipureintro; exact H21

/-- `isBackendS` implies `isBackendSG (fun _ => True)`. -/
theorem isBackendSG_of_true (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    isBackendS (hlc := hlc) (GF := GF) γ P W Pk Pkh Sv b Pr Hk ⊢
      isBackendSG (fun _ => iprop(True)) γ P W Pk Pkh Sv b Pr Hk := by
  iintro #Hb
  iapply isBackendSG_intro (fun _ => iprop(True)) γ P W Pk Pkh Sv b Pr Hk $$ Hb
  iintro !> %_; itrivial

/-- `isBackend` implies `isBackendG (fun _ => True)`. -/
theorem isBackendG_of_true (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) :
    isBackend (hlc := hlc) (GF := GF) γ P W Pk b Pr ⊢
      isBackendG (fun _ => iprop(True)) γ P W Pk b Pr := by
  iintro #Hb
  icases isBackend_S γ P W Pk b Pr $$ Hb with ⟨%Pkh, %Sv, %Hk, #HbS⟩
  iapply isBackendSG_isBackendG (fun _ => iprop(True)) γ P W Pk Pkh Sv b Pr
  iapply isBackendSG_of_true $$ HbS

/-- Releasing `isBackendG G` under `□ (∀ S, G S)`. -/
theorem isBackendG_release (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (Pr : GMap GoString BktData → IProp GF) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr -∗ □ (∀ S, G S) -∗
    isBackend γ P W Pk b Pr := by
  unfold isBackendG
  iintro ⟨%Pkh, %Sv, %Hk, #HbS⟩ #Hg
  iapply isBackendS_isBackend γ P W Pk Pkh Sv b Pr (Hk := Hk)
  iapply isBackendSG_release G γ P W Pk Pkh Sv b Pr Hk $$ HbS Hg

/-- Guarded projections matching `InvBatch.lean` / `InvBackend.lean` / `BeginCtx.lean`. -/
theorem isBackendG_bt (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b t : Loc) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      ∃ (db lg : Loc) (h : GoInterface) (Pkh Sv : IProp GF) (Hk : Data → IProp GF), beOf t ↦□ b ∗
        bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗
        bF go!"batchLimit" b ↦□ P.limit ∗ bF go!"hooks" b ↦□ h ∗ hooksSpecHG G γ P Pk Pkh Sv b t h Pr Hk ∗
        □ (Sv -∗ Pkh -∗ Pk) ∗
        sync.isMutex γ.mu (muOf t) (batchFreeG G γ P W Pk b t Pr) ∗ bDB γ db ∗ ⌜P.Wf⌝ := by
  unfold isBackendG
  iintro ⟨⟨%Pkh, %Sv, %HkC, #Hb⟩, #Ht⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t', %rt, %tm, %db, %lg, %h, #Ht', #-, #Hl, #Hlg, #Hlgn, #Hh, #Hbe, #-, #Hhs, #Hgb, #Hm, #-, #-, #-, #-, #-, #-, #Hdb, %HP, -⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  iexists db, lg, h, Pkh, Sv, HkC
  iframe #
  ipureintro
  exact HP

theorem isBackendG_b (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢
      ∃ (t rt db lg : Loc), bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗
        bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ metricsInv b ∗ beOf t ↦□ b ∗
        sync.isMutex γ.mu (muOf t) (batchFreeG G γ P W Pk b t Pr) ∗
        sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
        sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γ.db b) ∗
        bDB γ db ∗ cacheInv γ ∗ ⌜P.Wf⌝ := by
  unfold isBackendG
  iintro ⟨%Pkh, %Sv, %HkC, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, #Hrt, #Hl, #Hlg, #Hlgn, #Hh, #Hbe, #-, #Hhs, -, #Hm, #Hrm, #-, #-, #Hci, #Hmi, #Hmu, #Hdb, %HP, -⟩
  iexists t, rt, db, lg
  iframe #
  ipureintro
  exact HP

theorem isBackendG_dbFile (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢
      ∃ (db : Loc) (path : GoString),
        sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γ.db b) ∗
        bDB γ db ∗ bFile γ path ∗ dbFile db γ.db path := by
  unfold isBackendG
  iintro ⟨%Pkh, %Sv, %HkC, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmu, #Hdb, -, ⟨%path, #Hd, #Hf, -⟩, -⟩
  iexists db, path
  iframe #

/-- (gap 6) `dfInv`, from `defragMuOk`: what `Close` takes the closer's other half from. -/
theorem isBackendG_dfInv (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢ ∃ γL : GName, dfInv γ γL := by
  unfold isBackendG
  iintro ⟨%Pkh, %Sv, %HkC, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%path, -, -, #Hm, -⟩, -⟩
  iunfold defragMuOk at Hm
  icases Hm with ⟨%γm, -, %γL, #Hi⟩
  iexists γL
  iexact Hi

theorem metricsInv_of_isBackendG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢ metricsInv b := by
  unfold isBackendG
  iintro ⟨%Pkh, %Sv, %Hk, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hm, -⟩
  iexact Hm

theorem isBackendG_etcdVerifyOff (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢ ⌜EtcdVerifyOff (GF := GF)⌝ := by
  unfold isBackendG
  iintro ⟨%Pkh, %Sv, %Hk, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hv, -⟩
  ipureintro; exact Hv

theorem isBackendG_beginCtx (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢ beginCtx b := by
  iintro #Hb
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with ⟨%t, %rt, %db, %lg, #-, #-, #Hlg, #Hlgn, #Hmi, #-⟩
  unfold beginCtx
  iexists lg
  iframe #

theorem isBackendG_cmtInvE (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendG (hlc := hlc) (GF := GF) G γ P W Pk b Pr ⊢
      (∃ (Pkh : IProp GF) (Hk : Data → IProp GF) (md : BMode hlc GF), cmtInvMH γ P W Pk Pkh Pr md Hk ∗
        bModeTag γ md.tagOf) ∗
      ∃ path : GoString, ⌜γ.db.ns = dbNs path⌝ := by
  unfold isBackendG
  iintro ⟨%Pkh, %Sv, %Hk, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%path, -, #Hf, -⟩, -, -, #Hc⟩
  isplitr
  · iexists Pkh, Hk
    iexact Hc
  iexists path
  unfold dbFile
  iexact Hf

theorem isBackendSG_cmt (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
    (b t : Loc) (Pr : GMap GoString BktData → IProp GF) {Hk : Data → IProp GF} :
    isBackendSG (hlc := hlc) (GF := GF) G γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ⊢
      ∃ h : GoInterface, bF go!"hooks" b ↦□ h ∗ hooksSpecHG G γ P Pk Pkh Sv b t h Pr Hk ∗ □ (Sv -∗ Pkh -∗ Pk) ∗
        (∃ md : BMode hlc GF, cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf) ∗
        ∃ path : GoString, ⌜γ.db.ns = dbNs path⌝ := by
  iintro ⟨#Hb, #Ht⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t', %rt, %tm, %db, %lg, %h, #Ht', -, -, -, -, #Hh, -, -, #Hhs, #Hgb, -, -, -, -, -, -, -, -, -,
    ⟨%path, -, #Hf, -⟩, -, -, #Hc⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  iexists h
  iframe Hh Hhs Hgb Hc
  iexists path
  unfold dbFile
  iexact Hf

theorem isBackendSG_hkcLaw (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
    (b : Loc) (Pr : GMap GoString BktData → IProp GF) {Hk : Data → IProp GF} :
    isBackendSG (hlc := hlc) (GF := GF) G γ P W Pk Pkh Sv b Pr Hk ⊢ hkcLaw γ P W Pk := by
  iintro #Hb
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t', %rt, %tm, %db, %lg, %h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, #Hl, -⟩
  iexact Hl

/-! ## Guarded commit requests -/

/-- Guarded twin of `hooksReq`. -/
def hooksReqG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b t : Loc) (h : GoInterface) (X Y : IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho ∧ hooksTyOk ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ G st.S ∗ batchLocked γ P b st ∗ Pk ∗ X ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, G st'.S ∗ batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ Y ∗ Pr (rbData P st'.S) ∗
          □ Hk st'.S ∗ payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }})

instance hooksReqG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b t : Loc) (h : GoInterface) (X Y : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) : Persistent (hooksReqG G γ P Pk Pkh Sv b t h X Y Pr Hk) := by
  unfold hooksReqG; infer_instance

/-- Guarded twin of `commitReq`. -/
def commitReqG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X Y : IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ (X -∗ Y) ∨ ∃ (t : Loc) (h : GoInterface), bF go!"batchTx" b ↦□ t ∗
    bF go!"hooks" b ↦□ h ∗ hooksReqG G γ P Pk Pkh Sv b t h X Y Pr Hk)

instance commitReqG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X Y : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (commitReqG G γ P Pk Pkh Sv b X Y Pr Hk) := by
  unfold commitReqG; infer_instance

theorem commitReq_trueG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    ⊢ commitReqG (hlc := hlc) (GF := GF) G γ P Pk Pkh Sv b iprop(True) iprop(True) Pr Hk := by
  unfold commitReqG
  ileft
  iintro !> -
  itrivial

/-- Guarded twin of `hooksReqD`. -/
def hooksReqDG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b t : Loc) (h : GoInterface) (X : IProp GF) (Y : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho ∧ hooksTyOk ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ G st.S ∗ batchLocked γ P b st ∗ Pk ∗ X ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, G st'.S ∗ batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ Y st'.S ∗ Pr (rbData P st'.S) ∗
          □ Hk st'.S ∗ payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }})

instance hooksReqDG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b t : Loc) (h : GoInterface) (X : IProp GF) (Y : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (hooksReqDG G γ P Pk Pkh Sv b t h X Y Pr Hk) := by
  unfold hooksReqDG; infer_instance

/-- Guarded twin of `commitReqD`. -/
def commitReqDG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X : IProp GF) (Y : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ (X -∗ ∀ D : Data, Y D) ∨ ∃ (t : Loc) (h : GoInterface), bF go!"batchTx" b ↦□ t ∗
    bF go!"hooks" b ↦□ h ∗ hooksReqDG G γ P Pk Pkh Sv b t h X Y Pr Hk)

instance commitReqDG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X : IProp GF) (Y : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) : Persistent (commitReqDG G γ P Pk Pkh Sv b X Y Pr Hk) := by
  unfold commitReqDG; infer_instance

theorem commitReqD_trueG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    ⊢ commitReqDG (hlc := hlc) (GF := GF) G γ P Pk Pkh Sv b iprop(True) (fun _ => iprop(True)) Pr Hk := by
  unfold commitReqDG
  ileft
  iintro !> - %_
  itrivial

theorem commitReqD_of_commitReqG (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X Y : IProp GF) {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    commitReqG (hlc := hlc) (GF := GF) G γ P Pk Pkh Sv b X Y Pr Hk ⊢
      commitReqDG G γ P Pk Pkh Sv b X (fun _ => Y) Pr Hk := by
  unfold commitReqG commitReqDG hooksReqG hooksReqDG
  iintro (#Hw | ⟨%t, %h, #Ht, #Hh, %ho, %Hho, #Hs⟩)
  · ileft; iintro !> HX %_; iapply Hw $$ HX
  · iright; iexists t, h; iframe Ht Hh
    iexists ho; isplitr; · ipureintro; exact Hho
    iexact Hs

/-- Two-way conversion between `commitReqG G` and `commitReq` under `□ (∀ S, G S)`. -/
theorem commitReqG_release (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X Y : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    commitReqG (hlc := hlc) (GF := GF) G γ P Pk Pkh Sv b X Y Pr Hk -∗ □ (∀ S, G S) -∗
    commitReq γ P Pk Pkh Sv b X Y Pr Hk := by
  unfold commitReqG commitReq hooksReqG hooksReq
  iintro (#Hw | ⟨%t, %h, #Ht, #Hh, %ho, %Hho, #Hs⟩) #Hg
  · ileft; iexact Hw
  · iright; iexists t, h; iframe Ht Hh
    iexists ho; isplitr; · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> Hpre HΦ
    iapply Hs $$ %st %stop %m %u [Hpre]
    · iframe Hpre; iapply Hg $$ %st.S
    iintro !> ⟨%st', -, Hpost⟩
    iapply HΦ; iexists st'; iexact Hpost

theorem commitReqG_intro (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X Y : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    commitReq (hlc := hlc) (GF := GF) γ P Pk Pkh Sv b X Y Pr Hk -∗ □ (∀ S, G S) -∗
    commitReqG G γ P Pk Pkh Sv b X Y Pr Hk := by
  unfold commitReq commitReqG hooksReq hooksReqG
  iintro (#Hw | ⟨%t, %h, #Ht, #Hh, %ho, %Hho, #Hs⟩) #Hg
  · ileft; iexact Hw
  · iright; iexists t, h; iframe Ht Hh
    iexists ho; isplitr; · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> ⟨-, Hpre⟩ HΦ
    iapply Hs $$ %st %stop %m %u Hpre
    iintro !> ⟨%st', Hpost⟩
    iapply HΦ; iexists st'; iframe Hpost; iapply Hg $$ %st'.S

theorem commitReqDG_of_true (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X : IProp GF) (Y : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    commitReqD (hlc := hlc) (GF := GF) γ P Pk Pkh Sv b X Y Pr Hk ⊢
      commitReqDG (fun _ => iprop(True)) γ P Pk Pkh Sv b X Y Pr Hk := by
  unfold commitReqD commitReqDG hooksReqD hooksReqDG
  iintro (#Hw | ⟨%t, %h, #Ht, #Hh, %ho, %Hho, #Hs⟩)
  · ileft; iexact Hw
  · iright; iexists t, h; iframe Ht Hh
    iexists ho; isplitr; · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> ⟨-, Hpre⟩ HΦ
    iapply Hs $$ %st %stop %m %u Hpre
    iintro !> ⟨%st', Hpost⟩
    iapply HΦ; iexists st'; iframe Hpost

theorem commitReqDG_release (G : Data → IProp GF) (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF)
    (b : Loc) (X : IProp GF) (Y : Data → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    commitReqDG (hlc := hlc) (GF := GF) G γ P Pk Pkh Sv b X Y Pr Hk -∗ □ (∀ S, G S) -∗
      commitReqD γ P Pk Pkh Sv b X Y Pr Hk := by
  unfold commitReqDG commitReqD hooksReqDG hooksReqD
  iintro (#Hw | ⟨%t, %h, #Ht, #Hh, %ho, %Hho, #Hs⟩) #Hg
  · ileft; iexact Hw
  · iright; iexists t, h; iframe Ht Hh
    iexists ho; isplitr; · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> Hpre HΦ
    iapply Hs $$ %st %stop %m %u [Hpre]
    · iframe Hpre; iapply Hg $$ %st.S
    iintro !> ⟨%st', -, Hpost⟩
    iapply HΦ; iexists st'; iexact Hpost

end backend

end guardedCore

/-! ## Guarded stop protocol (`HasLC.hasLC`) -/

section guardedStop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

namespace backend

/-- Guarded twin of `stopReq`: stores `isBackendSG G` and `commitReqG G` so pre-release `Close`
can stop the backend before `G` is released. -/
def stopReqG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) : IProp GF :=
  iprop(∃ (Pkh Sv : IProp GF) (Hk : Data → IProp GF) (X Y : IProp GF),
    X ∗ commitReqG G γ P Pk Pkh Sv b X Y Pr Hk ∗
    isBackendSG G γ P W Pk Pkh Sv b Pr Hk ∗
    savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y)

/-- Guarded twin of `stopInv`. -/
def stopInvG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (sc : GoChan) (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) : IProp GF :=
  iprop(inv (bN.@"stop")
    iprop((ownBroadcastChan sc γsc (stopQ γ) .Pending ∗ dghostVar γ.sdn (DFrac.own 1) false ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True) ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True)) ∨
     (ghostVar γ.cls (1 : Qp).half () ∗
       ((dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗ stopReqG G γ P W Pk b Pr) ∨ runTok γ))))

instance stopInvG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (sc : GoChan) (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    Persistent (stopInvG (GF := GF) G γ P W Pk b sc γsc Pr) := by
  unfold stopInvG; infer_instance

/-- Guarded twin of `isStopChansAtM`. -/
def isStopChansAtMG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (sc dc : GoChan) (γsc γdc : ChanNames) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗
    ownBroadcastChan sc γsc (stopQ γ) .Unknown ∗ ownBroadcastChan dc γdc (bDoneEscM γ P W Pk t) .Unknown ∗
    stopInvG G γ P W Pk b sc γsc Pr ∗ bModeTag γ t)

instance isStopChansAtMG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (sc dc : GoChan) (γsc γdc : ChanNames) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isStopChansAtMG (GF := GF) G γ P W Pk b sc dc γsc γdc t Pr) := by
  unfold isStopChansAtMG stopInvG; infer_instance

/-- Guarded twin of `isStopChansM`. -/
def isStopChansMG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (t : Option Fs.Ino) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ (sc dc : GoChan) (γsc γdc : ChanNames), isStopChansAtMG G γ P W Pk b sc dc γsc γdc t Pr)

instance isStopChansMG_persistent (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (t : Option Fs.Ino) (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isStopChansMG (GF := GF) G γ P W Pk b t Pr) := by
  unfold isStopChansMG; infer_instance

/-- Two-way release of `stopInvG G` into `stopInv` once `□ (∀ S, G S)` holds. -/
theorem stopInvG_release (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (sc : GoChan) (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    stopInvG (GF := GF) G γ P W Pk b sc γsc Pr -∗ □ (∀ S, G S) -∗
    stopInv γ P W Pk b sc γsc Pr := by
  iintro #HI #Hg
  unfold stopInvG stopInv
  iapply inv_iff $$ HI
  inext; imodintro
  isplit
  · iintro (Hp | ⟨Hcls, (⟨Ho, Hreq⟩ | Hrt)⟩)
    · ileft; iexact Hp
    · iright; iframe Hcls; ileft; iframe Ho
      iunfold stopReqG at Hreq; iunfold stopReq
      icases Hreq with ⟨%Pkh, %Sv, %Hk, %X, %Y, HX, #Hcr, #HbS, Hrq⟩
      iexists Pkh, Sv, Hk, X, Y; iframe HX Hrq
      isplitr
      · iapply commitReqG_release G γ P Pk Pkh Sv b X Y Pr Hk $$ Hcr Hg
      · iapply isBackendSG_release G γ P W Pk Pkh Sv b Pr Hk $$ HbS Hg
    · iright; iframe Hcls; iright; iexact Hrt
  · iintro (Hp | ⟨Hcls, (⟨Ho, Hreq⟩ | Hrt)⟩)
    · ileft; iexact Hp
    · iright; iframe Hcls; ileft; iframe Ho
      iunfold stopReq at Hreq; iunfold stopReqG
      icases Hreq with ⟨%Pkh, %Sv, %Hk, %X, %Y, HX, #Hcr, #HbS, Hrq⟩
      iexists Pkh, Sv, Hk, X, Y; iframe HX Hrq
      isplitr
      · iapply commitReqG_intro G γ P Pk Pkh Sv b X Y Pr Hk $$ Hcr Hg
      · iapply isBackendSG_intro G γ P W Pk Pkh Sv b Pr Hk $$ HbS Hg
    · iright; iframe Hcls; iright; iexact Hrt

theorem stopInvG_intro (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (sc : GoChan) (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    stopInv (GF := GF) γ P W Pk b sc γsc Pr -∗ □ (∀ S, G S) -∗
    stopInvG G γ P W Pk b sc γsc Pr := by
  iintro #HI #Hg
  unfold stopInv stopInvG
  iapply inv_iff $$ HI
  inext; imodintro
  isplit
  · iintro (Hp | ⟨Hcls, (⟨Ho, Hreq⟩ | Hrt)⟩)
    · ileft; iexact Hp
    · iright; iframe Hcls; ileft; iframe Ho
      iunfold stopReq at Hreq; iunfold stopReqG
      icases Hreq with ⟨%Pkh, %Sv, %Hk, %X, %Y, HX, #Hcr, #HbS, Hrq⟩
      iexists Pkh, Sv, Hk, X, Y; iframe HX Hrq
      isplitr
      · iapply commitReqG_intro G γ P Pk Pkh Sv b X Y Pr Hk $$ Hcr Hg
      · iapply isBackendSG_intro G γ P W Pk Pkh Sv b Pr Hk $$ HbS Hg
    · iright; iframe Hcls; iright; iexact Hrt
  · iintro (Hp | ⟨Hcls, (⟨Ho, Hreq⟩ | Hrt)⟩)
    · ileft; iexact Hp
    · iright; iframe Hcls; ileft; iframe Ho
      iunfold stopReqG at Hreq; iunfold stopReq
      icases Hreq with ⟨%Pkh, %Sv, %Hk, %X, %Y, HX, #Hcr, #HbS, Hrq⟩
      iexists Pkh, Sv, Hk, X, Y; iframe HX Hrq
      isplitr
      · iapply commitReqG_release G γ P Pk Pkh Sv b X Y Pr Hk $$ Hcr Hg
      · iapply isBackendSG_release G γ P W Pk Pkh Sv b Pr Hk $$ HbS Hg
    · iright; iframe Hcls; iright; iexact Hrt

theorem isStopChansAtMG_release (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (sc dc : GoChan) (γsc γdc : ChanNames) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    isStopChansAtMG (GF := GF) G γ P W Pk b sc dc γsc γdc t Pr -∗ □ (∀ S, G S) -∗
    isStopChansAtM γ P W Pk b sc dc γsc γdc t Pr := by
  unfold isStopChansAtMG isStopChansAtM
  iintro ⟨#H1, #H2, #H3, #H4, #Hinv, #Ht⟩ #Hg
  iframe H1 H2 H3 H4 Ht
  iapply stopInvG_release G γ P W Pk b sc γsc Pr $$ Hinv Hg

theorem isStopChansAtMG_intro (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (sc dc : GoChan) (γsc γdc : ChanNames) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    isStopChansAtM (GF := GF) γ P W Pk b sc dc γsc γdc t Pr -∗ □ (∀ S, G S) -∗
    isStopChansAtMG G γ P W Pk b sc dc γsc γdc t Pr := by
  unfold isStopChansAtM isStopChansAtMG
  iintro ⟨#H1, #H2, #H3, #H4, #Hinv, #Ht⟩ #Hg
  iframe H1 H2 H3 H4 Ht
  iapply stopInvG_intro G γ P W Pk b sc γsc Pr $$ Hinv Hg

theorem isStopChansMG_release (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (t : Option Fs.Ino) (Pr : GMap GoString BktData → IProp GF) :
    isStopChansMG (GF := GF) G γ P W Pk b t Pr -∗ □ (∀ S, G S) -∗
    isStopChansM γ P W Pk b t Pr := by
  unfold isStopChansMG isStopChansM
  iintro ⟨%sc, %dc, %γsc, %γdc, #H⟩ #Hg
  iexists sc, dc, γsc, γdc
  iapply isStopChansAtMG_release G γ P W Pk b sc dc γsc γdc t Pr $$ H Hg

theorem isStopChansMG_intro (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (b : Loc) (t : Option Fs.Ino) (Pr : GMap GoString BktData → IProp GF) :
    isStopChansM (GF := GF) γ P W Pk b t Pr -∗ □ (∀ S, G S) -∗
    isStopChansMG G γ P W Pk b t Pr := by
  unfold isStopChansM isStopChansMG
  iintro ⟨%sc, %dc, %γsc, %γdc, #H⟩ #Hg
  iexists sc, dc, γsc, γdc
  iapply isStopChansAtMG_intro G γ P W Pk b sc dc γsc γdc t Pr $$ H Hg

theorem stop_takeG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
    (b : Loc) (sc : GoChan) (γsc : ChanNames)
    (Pr : GMap GoString BktData → IProp GF) (X Y : IProp GF) {Hk : Data → IProp GF} :
    stopInvG (GF := GF) G γ P W Pk b sc γsc Pr ∗ bOpen γ 1 ∗ X ∗ commitReqG G γ P Pk Pkh Sv b X Y Pr Hk ∗
      isBackendSG G γ P W Pk Pkh Sv b Pr Hk ∗ £ 1 ⊢
      |={⊤}=> ▷ ownBroadcastChan sc γsc (stopQ γ) .Pending ∗ stopQ γ ∗
        ghostVar γ.cls (1 : Qp).half () ∗ savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y := by
  iintro ⟨#Hinv, Ho, HX, #Hreq, #HbS, Hlc⟩
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  unfold stopInvG
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑(bN.@"stop")) $$ Hlc Hi with Hi
  icases Hi with (⟨Hpend, Hsdn, Hrq1, Hrq2⟩ | ⟨Hcls', -⟩)
  · imod dghostVar_update true γ.sdn false $$ Hsdn with Hsdn
    imod dghostVar_persist γ.sdn 1 true $$ Hsdn with #Hsdn
    imod saved_prop_update_halves Y γ.rq iprop(True) iprop(True) $$ Hrq1 Hrq2 with ⟨Hrq1, Hrq2⟩
    ihave ⟨Hcls, Hclaim⟩ : iprop(ghostVar γ.cls (1 : Qp).half () ∗ ghostVar γ.cls (1 : Qp).half ())
      $$ [Hcls]
    · iapply ghostVar_split γ.cls () (1 : Qp).half (1 : Qp).half
      rw [Qp.half_add_half]; iexact Hcls
    imod Hclose $$ [Hcls Ho HX Hrq1] with -
    · inext
      iright
      iframe Hcls
      ileft
      iframe Ho
      unfold stopReqG
      iexists Pkh, Sv, Hk, X, Y
      iframe HX Hreq HbS Hrq1
    imodintro
    iframe Hpend Hclaim Hrq2
    unfold stopQ
    iexact Hsdn
  · icombine Hcls Hcls' gives % ⟨Hv, -⟩
    exfalso
    revert Hv
    grind

theorem stop_getG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (sc : GoChan) (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    stopInvG (GF := GF) G γ P W Pk b sc γsc Pr ∗ stopQ γ ∗ runTok γ ∗ £ 1 ⊢
      |={⊤}=> dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗ stopReqG G γ P W Pk b Pr := by
  iintro ⟨#Hinv, #Hq, Ht, Hlc⟩
  unfold stopInvG
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑(bN.@"stop")) $$ Hlc Hi with Hi
  icases Hi with (⟨-, Hsdn, -⟩ | ⟨Hcls, (⟨Ho, Hrq⟩ | Ht')⟩)
  · unfold stopQ
    icombine Hsdn Hq gives %Hc
    exact absurd Hc.2 (by decide)
  · imod Hclose $$ [Hcls Ht] with -
    · inext
      iright
      iframe Hcls
      iright
      iexact Ht
    imodintro
    iframe Ho Hrq
  · unfold runTok
    icombine Ht Ht' gives % ⟨Hv, -⟩
    exfalso
    revert Hv
    grind

theorem bDoneEscX_takeG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (O : IProp GF) (b : Loc) (sc : GoChan) (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    ⊢ bDoneEscX (GF := GF) γ O -∗ stopInvG G γ P W Pk b sc γsc Pr -∗ stopQ γ -∗
      ghostVar γ.cls (1 : Qp).half () -∗ £ 1 -∗ £ 1 ={⊤}=∗
      O ∗ ∃ Y : IProp GF, savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y ∗ Y := by
  iintro #Hesc #Hinv #Hq Hclaim Hlc1 Hlc2
  iunfold bDoneEscX at Hesc
  iinv Hesc with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑(bN.@"dbesc")) $$ Hlc1 Hi with Hi
  icases Hi with (Hout | Hcl2)
  rotate_left
  · unfold stopInvG
    iinv Hinv with Hs Hsclose
    imod lc_fupd_elim_later (E := (⊤ \ ↑(bN.@"dbesc")) \ ↑(bN.@"stop")) $$ Hlc2 Hs with Hs
    icases Hs with (⟨-, Hsdn, -⟩ | ⟨Hcl3, -⟩)
    · iexfalso
      unfold stopQ
      icombine Hsdn Hq gives %Hc
      exact absurd Hc.2 (by decide)
    · iexfalso
      icombine Hclaim Hcl2 as H12
      icombine H12 Hcl3 gives % ⟨Hv, -⟩
      exfalso; revert Hv; grind
  imod Hclose $$ [Hclaim] with -
  · inext; iright; iexact Hclaim
  imodintro
  iexact Hout

end backend

end guardedStop

/-! ## Guarded backend operation specs (`specG`) -/

section guardedSpecsAnyHlc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

-- Group 1: read-only & bucket creation ops (do not touch `G` beyond accepting `isBackendG G`)

abbrev backend.backend.BatchTx.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"BatchTx")) (Val #()))
  {{ (t : Loc), RET #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t);
      bF go!"batchTx" b ↦□ t }}

abbrev backend.backend.ReadTx.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"ReadTx")) (Val #()))
  {{ (rt : Loc), RET #(interface.mkOk (go.GoType.PointerType readTx.ty) #rt);
      bF go!"readTx" b ↦□ rt }}

abbrev backend.backend.SizeInUse.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"SizeInUse")) (Val #()))
  {{ (n : w64), RET #n; True }}

abbrev backend.readTx.RLock.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc) (qo : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rdTok γ P b ∗ bOpen γ qo }}
    (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"RLock")) (Val #()))
  {{ RET #(); ∃ (rtx : Loc) (rv : RView), rtHeld γ P b rtx rv ∗ bOpen γ qo }}

abbrev backend.readTx.RUnlock.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc) (rtx : Loc) (rv : RView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeld γ P b rtx rv }}
    (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"RUnlock")) (Val #()))
  {{ RET #(); rdTok γ P b }}

abbrev backend.readTx.UnsafeRange.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc) (rtx : Loc) {nm : DBNames} (rv : RView)
    (p : Qp) (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString)
    (dk de : DFrac) (limit : w64),
  (endKey = slice.nil ↔ eb = []) → (sint.Z (rangeLimit eb limit) ≤ 1 ∨ bi.safe = true) → P.has bi →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeldFN γ P b rtx nm rv p ∗
      isBucket bk bi ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
    (App (App (App (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"UnsafeRange")) (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
  {{ (keys vals : GoSlice), RET (PairV #keys #vals); rtHeldFN γ P b rtx nm rv p ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗ kvsOutRd nm rtx keys vals (rtRange rv bi kb eb limit) }}

abbrev backend.readTx.UnsafeRange.specBLG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc) (rtx : Loc) {nm : DBNames} (rv : RView)
    (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString)
    (dk de : DFrac) (limit : w64),
  (endKey = slice.nil ↔ eb = []) → (sint.Z (rangeLimit eb limit) ≤ 1 ∨ bi.safe = true) → P.has bi →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeldBLN γ P b rtx nm rv ∗
      isBucket bk bi ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
    (App (App (App (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"UnsafeRange")) (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
  {{ (keys vals : GoSlice), RET (PairV #keys #vals); rtHeldBLN γ P b rtx nm rv ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗ kvsOutRd nm rtx keys vals (rtRange rv bi kb eb limit) }}

abbrev backend.batchTx.UnsafeCreateBucket.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess)
    (bk : GoInterface) (bi : BucketInfo),
  0 < bi.name.length → bi.name.length ≤ maxKeySize →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeCreateBucket")) (Val #bk))
  {{ RET #(); btW γ t (st.create bi) }}

abbrev backend.batchTxBuffered.UnsafeCreateBucket.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess)
    (bk : GoInterface) (bi : BucketInfo),
  P.has bi → 0 < bi.name.length → bi.name.length ≤ maxKeySize → sint.Z st.pend + 1 < 2 ^ 58 →
  ∀ (c k : Bool) {_hkc : k ≤ c},
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗
      isBucket bk bi ∗ rbPut γ P bi.name st.S k }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeCreateBucket")) (Val #bk))
  {{ RET #(); batchLocked γ P b (st.create bi) c ∗ rbPut γ P bi.name (st.create bi).S k }}

-- Group 2: batch mutex, commit, unlock, and stop ops (threading `G st.S`)

abbrev backend.batchTx.safePending.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b t : Loc) (u : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half u }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"safePending")) (Val #()))
  {{ (p : w64), RET #p; dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      ghostVar γ.used (1 : Qp).half u ∗ (⌜p = W64 0⌝ ∨ monoNatLbOwn γ.wbc (u + 1)) }}

abbrev backend.batchTx.lock.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (qo : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ dghostVar γ.opn (DFrac.own qo) false }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"lock")) (Val #()))
  {{ RET #(); ∃ st : BSess, batchLocked γ P b st ∗ ⌜freeOk P st ∧ st.cnt.p0 = sint.nat st.pend⌝ ∗
      (G st.S ∗ W ∗ Pk ∗ Pr (rbData P st.S)) ∗ dghostVar γ.opn (DFrac.own qo) false }}

abbrev backend.batchTx.LockOutsideApply.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (qo : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"LockOutsideApply")) (Val #()))
  {{ RET #(); ∃ st : BSess, batchLocked γ P b st ∗ ⌜freeOk P st ∧ st.cnt.p0 = sint.nat st.pend⌝ ∗
      (G st.S ∗ W ∗ Pk ∗ Pr (rbData P st.S)) ∗ bOpen γ qo }}

abbrev backend.batchTxBuffered.LockOutsideApply.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (qo : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
  {{ RET #(); ∃ st : BSess, batchLocked γ P b st ∗ ⌜freeOk P st ∧ st.cnt.p0 = sint.nat st.pend⌝ ∗
      (G st.S ∗ W ∗ Pk ∗ Pr (rbData P st.S)) ∗ bOpen γ qo }}

abbrev backend.batchTx.Unlock.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b t : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ sync.ownMutex γ.mu (muOf t) ∗
      ((∃ (st : BSess) (db : Loc), batchPhys γ P b t db st ∗ batchGhostAt γ P st true ∗
          ⌜freeOk P st⌝ ∗ (G st.S ∗ W ∗ Pk ∗ Pr (rbData P st.S))) ∨
       (pendOf t ↦ W64 0 ∗ bStopped γ)) }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"Unlock")) (Val #()))
  {{ RET #(); True }}

abbrev backend.batchTx.commit.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t db : Loc) (st : BSess)
    (stop : Bool) (n : Nat) (F : IProp GF) (md : BMode hlc GF) (kp : Bool),
  armStep γ P W Pk γ.db.ns F st.S n →
  mkStep P st.C st.S (dlR P st.dl) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗
      bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
      sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      (if stop then (if kp then iprop(F ∗ cntLb γ n) else iprop(stopPay γ ∗ F)) else iprop(F ∗ cntLb γ n)) ∗
      cmtCertR γ P W Pkh Pr F st.C st.S md Hk ∗ fkRd γ P (st.S, ⟨∅, W64 0⟩) ∗ dpdHalf γ P st ∗
      ⌜st.pend = W64 0 → st.S = st.C⌝ }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"commit")) (Val #stop))
  {{ RET #(); sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗ dpdHalf γ P st ∗
      ((⌜st.pend = W64 0 ∧ stop = false⌝ ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
          dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S) ∨
       (⌜¬ (st.pend = W64 0 ∧ stop = false)⌝ ∗ ownDBN db γ.db st.nm st.S ∗ pendOf t ↦ W64 0 ∗
        ∃ tx' : Loc, txFOf t ↦ tx' ∗
          (if stop then (if kp then iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ wrTok st.nm)
              else iprop(bStopped γ ∗ (∃ t, bModeTag γ t ∗ stopOutM γ t st.S) ∗ F))
           else iprop(ownWTx tx' st.nm st.S st.S ∗ txDB tx' st.nm db ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S)))) }}

abbrev backend.batchTxBuffered.unsafeCommit.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t rt : Loc) (st : BSess)
    (win stop : Bool) (m u : Nat) (X : IProp GF) (Y : Data → IProp GF) (L' : VData) (c : Bool)
    (Sc : List GoString) (Rr : IProp GF) (E : CoPset) (n : Nat) (Qw : IProp GF),
  ↑rbClaimN ⊆ E → (stop = true → m ≠ 0 → Sc = []) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendSG G γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗
      batchLockedW γ P b st win c ∗ G st.S ∗ Pk ∗ Pr (rbData P st.S) ∗ rtRes γ P rt 1 ∗
      ⌜sint.Z st.pend + P.hookMax < 2 ^ 58 ∧ st.cnt.p0 = sint.nat st.pend ∧
        (∀ nm i, P.BT.lookup nm = some i → P.HB nm = false → bkOf st.W.bks i = []) ∧
        (∀ n, P.RB n = true → st.tk n = .idle ∨ st.tk n = .del)⌝ ∗
      (if win then thinV γ (sData P st.S) L' else thinV γ (sData P st.S) (vData P (st.C, st.R))) ∗
      ⌜win = true → st.win = true ∧ dlsOk P st L'⌝ ∗ ⌜st.cnt.hw = false⌝ ∗
      payIn γ st stop m u ∗ X ∗ commitReqDG G γ P Pk Pkh Sv b X Y Pr Hk ∗
      ⌜Sc.Nodup ∧ (c = false ∨ ∀ n, st.cw n = true → n ∈ Sc)⌝ ∗ Rr ∗
      rbAcc γ Sc (fun n _ v => v = bktOf st.S n) Rr E ∗
      cntLb γ n ∗ (if win then iprop(bView γ 1 L' -∗ W ∗ Qw) else W) }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"unsafeCommit")) (Val #stop))
  {{ RET #(); (∃ D : Data, Y D ∗ (⌜stop = true⌝ ∨ bSynced γ D)) ∗ Rr ∗
        (if stop then (if m = 0 then rtRes γ P rt 1 else iprop(True)) else rtRes γ P rt 1) ∗ Pk ∗
      Pr (rbData P st.S) ∗ payOut γ stop m ∗
      (if stop then (if m = 0 then iprop(sync.ownMutex γ.mu (muOf t) ∗ pendOf t ↦ W64 0 ∗ bStopped γ ∗
          (∃ tg, bModeTag γ tg ∗ bDBOutGM γ P tg) ∗ threadTok)
          else kpOut γ P b t rt st G)
       else iprop(∃ (st' : BSess) (db : Loc), sync.ownMutex γ.mu (muOf t) ∗ batchPhys γ P b t db st' ∗
          batchGhostAt γ P st' true ∗ G st'.S ∗
          ⌜freeOk P st' ∧ vData P (st'.C, st'.R) = sData P st.S ∧ st'.pend = W64 0 ∧
            rbData P st'.S = rbData P st.S⌝)) ∗
      (if stop then (if win then iprop(W ∗ Qw) else W) else iprop(cntLb γ (n + 1) ∗
        (if win then iprop(W ∗ Qw) else W))) }}

abbrev backend.batchTxBuffered.commit.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t rt : Loc) (st : BSess)
    (win stop : Bool) (m u : Nat) (X : IProp GF) (Y : Data → IProp GF) (L' : VData) (c : Bool)
    (Sc : List GoString) (Rr : IProp GF) (E : CoPset) (n : Nat) (Qw : IProp GF),
  ↑rbClaimN ⊆ E → (stop = true → m = 0) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendSG G γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗
      batchLockedW γ P b st win c ∗ G st.S ∗ Pk ∗ Pr (rbData P st.S) ∗
      ⌜sint.Z st.pend + P.hookMax < 2 ^ 58 ∧ st.cnt.p0 = sint.nat st.pend ∧
        (∀ nm i, P.BT.lookup nm = some i → P.HB nm = false → bkOf st.W.bks i = []) ∧
        (∀ n, P.RB n = true → st.tk n = .idle ∨ st.tk n = .del)⌝ ∗
      (if win then thinV γ (sData P st.S) L' else thinV γ (sData P st.S) (vData P (st.C, st.R))) ∗
      ⌜win = true → st.win = true ∧ dlsOk P st L'⌝ ∗ ⌜st.cnt.hw = false⌝ ∗
      payIn γ st stop m u ∗ X ∗ commitReqDG G γ P Pk Pkh Sv b X Y Pr Hk ∗
      ⌜Sc.Nodup ∧ (c = false ∨ ∀ n, st.cw n = true → n ∈ Sc)⌝ ∗ Rr ∗
      rbAcc γ Sc (fun n _ v => v = bktOf st.S n) Rr E ∗
      cntLb γ n ∗ (if win then iprop(bView γ 1 L' -∗ W ∗ Qw) else W) }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"commit")) (Val #stop))
  {{ RET #(); (∃ D : Data, Y D ∗ (⌜stop = true⌝ ∨ bSynced γ D)) ∗ Rr ∗ Pk ∗ Pr (rbData P st.S) ∗
      payOut γ stop m ∗
      (if stop then iprop(sync.ownMutex γ.mu (muOf t) ∗ pendOf t ↦ W64 0 ∗ bStopped γ ∗
          (∃ tg, bModeTag γ tg ∗ bDBOutGM γ P tg) ∗ threadTok)
       else iprop(∃ (st' : BSess) (db : Loc), sync.ownMutex γ.mu (muOf t) ∗ batchPhys γ P b t db st' ∗
          batchGhostAt γ P st' true ∗ G st'.S ∗
          ⌜freeOk P st' ∧ vData P (st'.C, st'.R) = sData P st.S ∧ st'.pend = W64 0 ∧
            rbData P st'.S = rbData P st.S⌝)) ∗
      (if stop then (if win then iprop(W ∗ Qw) else W) else iprop(cntLb γ (n + 1) ∗
        (if win then iprop(W ∗ Qw) else W))) }}

abbrev backend.batchTxBuffered.Unlock.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess) (Q : IProp GF)
    (S : GoString → Prop) (r : GMap GoString BktData) (Sc : List GoString)
    (rc : GMap GoString BktData) (Rr Rr' : IProp GF) (E : CoPset),
  ↑rbClaimN ⊆ E →
  st.cnt.hw = false → sint.Z st.pend + P.hookMax < 2 ^ 58 → Sc.Nodup →
  (∀ n, st.cw n = true → n ∈ Sc) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st true ∗
      G st.S ∗ wbTok γ ∗ rbPart γ S r ∗ rbPartR γ (fun n => n ∈ Sc) rc ∗ Rr ∗
      rbAcc γ Sc (unlockOk P st) Rr E ∗ rbConf γ Sc (fun n => bktOf st.S n) Rr Rr' E ∗
      ((thinV γ (sData P st.S) (vData P (st.C, st.R)) ∗
         ⌜∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []⌝ ∗ W ∗ Pk ∗
         Pr (rbData P st.S) ∗ Q) ∨
       (∃ (vd : VData) (q : Qp), ⌜sbKept P st⌝ ∗ bView γ q vd ∗ Pk ∗ Pr (rbData P st.S) ∗
         publishView γ P st vd q W Q)) }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Unlock")) (Val #()))
  {{ RET #(); Q ∗ rbOwnIn γ S r ∗ rbOwnInR γ (fun n => n ∈ Sc) rc ∗ Rr' }}

abbrev backend.batchTxBuffered.Unlock.specBareRG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess) (Q : IProp GF),
  st.cnt.hw = false → sint.Z st.pend + P.hookMax < 2 ^ 58 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗
      G st.S ∗ wbTok γ ∗
      ((thinV γ (sData P st.S) (vData P (st.C, st.R)) ∗
         ⌜∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []⌝ ∗ W ∗ Pk ∗
         Pr (rbData P st.S) ∗ Q) ∨
       (∃ vd : VData, ⌜sbKept P st⌝ ∗ bView γ 1 vd ∗ Pk ∗ Pr (rbData P st.S) ∗
         (bView γ 1 (relog P vd st) -∗ W ∗ Q))) }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Unlock")) (Val #()))
  {{ RET #(); Q }}

theorem backend.batchTxBuffered.Unlock.bareRG
    (h : backend.batchTxBuffered.Unlock.specG (hlc := hlc) (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Unlock.specBareRG (hlc := hlc) (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b t st Q Hhw Hroom
  iintro %Φ ⟨#Hpkg, #Hb, #Ht, Hl, HG, Hwb, Hbr⟩ HΦ
  icases batchLocked_cwOk γ P b st false $$ Hl with ⟨Hl, %Hcw⟩
  ihave Hl := batchLocked_claimed γ P b st $$ Hl
  ihave Hn : rbPart (GF := GF) γ (fun _ => False) (∅ : GMap GoString BktData) $$ []
  · iapply rbPart_none
  ihave Hrc := rbPartR_nil (hG := hG) γ (∅ : GMap GoString BktData)
  ihave #Hacc := rbAcc_nil (hG := hG) γ (unlockOk P st) iprop(True) ⊤
  ihave Hcf := rbConf_nil (hG := hG) γ (fun n => bktOf st.S n) iprop(True) ⊤
  iapply (h G γ P W Pk Pr b t st Q (fun _ => False) ∅ [] ∅ iprop(True) iprop(True) ⊤
      CoPset.subseteq_top Hhw Hroom List.nodup_nil
      (fun n hn => by rw [Hcw rfl Hhw n] at hn; cases hn)) $$ %Φ [Hl HG Hwb Hn Hrc Hcf Hbr]
  · iframe Hl HG Hwb Hn Hrc Hcf; iframe #
    icases Hbr with (H | H)
    · ileft; iexact H
    iright; iapply publishView.direct $$ H
  inext
  iintro ⟨HQ, -, -, -⟩
  iapply HΦ
  iexact HQ

abbrev backend.batchTxBuffered.CommitAndStop.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b : Loc) (t : Loc)
    (X Y : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendSG G γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      X ∗ commitReqG G γ P Pk Pkh Sv b X Y Pr Hk }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"CommitAndStop")) (Val #()))
  {{ RET #(); bStopped γ ∗ (∃ tg, bModeTag γ tg ∗ bDBOutM γ P W Pk tg) ∗ Y ∗ threadTok }}

end guardedSpecsAnyHlc

section guardedSpecsLC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

abbrev backend.backend.run.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (sc dc : GoChan) (γsc γdc : ChanNames)
    (u : Nat) (d : _root_.Perennial.time.Duration) (tg : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ isStopChansAtMG G γ P W Pk b sc dc γsc γdc tg Pr ∗
      bF go!"batchInterval" b ↦□ d ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P W Pk tg) .Pending ∗ runTok γ ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half u }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"run")) (Val #()))
  {{ RET #(); threadTok }}

abbrev backend.backend.Close.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b : Loc) (X Y : IProp GF)
    (t : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendSG G γ P W Pk Pkh Sv b Pr Hk ∗ isStopChansMG G γ P W Pk b t Pr ∗ bOpen γ 1 ∗
      X ∗ commitReqG G γ P Pk Pkh Sv b X Y Pr Hk }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err;
      Y ∗ ∃ D : Data, bStopView γ P W Pk D ∗
        ((⌜err = GoInterface.nil⌝ ∗ bClosedM γ t D) ∨ ⌜¬ dbCloseOk⌝) }}

end guardedSpecsLC

end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).
I-L, I-B, I-F. **Guarded fresh meta predicate, `pr89`-compatible hook certificate producer, and real
`UnsafeSave` / `hooksOk` preservation** (#92 7699020299):
* `freshMetaZero` (`meta82`), `latePublished` (`pub86`), `freshMetaMarker` (`marker86`),
  `freshMetaMarker_init` (`init86`), `freshMetaMarker_move` (`move86`), `freshMetaMarker_save` (`save86`).
* `freshRtMeta` (`tm86`), `freshRtMeta_agree`, `freshRtMeta_pack`, `obs_freshRtMeta` (`obs86`),
  `freshRtMeta_claimLaw_direct`, `freshRtMeta_claimLaw`, `freshRtMeta_claimLaw_none` (`claim86`, at tag `none`).
* `srvHkcLaw_freshRt`, `snap_createR_freshRt`.
* `lkCertW_writer_pub` (generalizing `hook87` to `fun v => srvPr γr k0 γ.ph.ls v ∗ Guard v` for any `Guard`)
  and `freshRestCold`/`freshRestHot`/`freshRestProtect`/`freshRestPr` (`pr89`) + `lkCertW_writer_freshRestPr`.
* Real `UnsafeSave` & `hooksOk` preservation at `freshRtMeta`:
  - Variant 1 (`ci_hook_runFresh`, `ci_saveFresh`, `hooksOk_server_fresh`, `openSeed_hooksWriter_fresh`):
    at untouched `ciSaved gBoot cl γA`, active saves close unconditionally via `lkCertW_writer_pub` +
    `hookTM`'s claim-key preservation + `freshMetaMarker_save`; retired saves (`CommitSaveAuL.lean:108-172`)
    isolate the single missing producer `hRet : applyRetired γA ⊢ latePublished lw`.
  - Variant 2 (`ciSavedFresh`, `next_entry_savedFresh`, `ci_hook_runFresh_ci`, `ci_saveFresh_ci`,
    `hooksOk_server_fresh_ci`, `openSeed_hooksWriter_fresh_ci`, `etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh`):
    pairs `ciSaved` with `(⌜k = W64 0⌝ ∨ latePublished lw)`, closing BOTH active AND retired `UnsafeSave`
    unconditionally (zero `hRet` premise, zero change to `consInv`/`bootRest`/`CommitSaveAuL`/`savedHookQ`).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentStartup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SavedHookRun

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
open Classical
namespace Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
open go_etcd_io.etcd.server.v3.storage.schema
open mvcc.api srvApi

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-! ### Guarded fresh meta predicate (`meta82`, `pub86`, `marker86`, `tm86`, `obs86`, `claim86`) -/

/-- I-L, I-B. Pre-publication fresh metadata condition: index/term `(0, 0)` and the lease-primary
claim key absent from the `meta` bucket (`meta82`). -/
def freshMetaZero (S : Data) : Prop :=
  metaIs S (W64 0, W64 0) ∧ dget S metaName leasePrimaryClaimKeyBytes = none

/-- I-L, I-B. Persistent witness that the server's late slot `lw` has published (`pub86`). -/
def latePublished (lw : GName) : IProp GF :=
  iprop(∃ nm : SrvLate, latePub lw nm)

instance latePublished_persistent (lw : GName) : Persistent (latePublished (GF := GF) lw) := by
  unfold latePublished; infer_instance

theorem lendRead_latePublished (lw : GName) (b : Bool) :
    lendRead (GF := GF) lw b ⊢ lendRead lw b ∗ latePublished lw := by
  iintro H
  iunfold lendRead at H
  icases H with ⟨%nm, #Hp, Hg⟩
  isplitl [Hg]
  · iunfold lendRead; iexists nm; iframe Hp Hg
  · iunfold latePublished; iexists nm; iexact Hp

/-- I-L, I-B. Persistent guarded marker for the fresh batch lock: either the `meta` bucket is still at
`(0, 0)` with no lease-primary claim key (`freshMetaZero`), or the link `lw` has published (`marker86`). -/
def freshMetaMarker (lw : GName) (D : Data) : IProp GF :=
  iprop(⌜freshMetaZero D⌝ ∨ latePublished lw)

instance freshMetaMarker_persistent (lw : GName) (D : Data) :
    Persistent (freshMetaMarker (GF := GF) lw D) := by
  unfold freshMetaMarker; infer_instance

/-- I-L, I-B. Initial pre-create data satisfies `freshMetaMarker` (`init86`). -/
theorem freshMetaMarker_init (lw : GName) (D : Data) (h : preCreateB D) :
    ⊢ freshMetaMarker (GF := GF) lw D := by
  iunfold freshMetaMarker; ileft; ipureintro
  have hw := (preCreateB_window h).1
  exact ⟨hw.2.2.2.2.2.2.1, hw.2.1⟩

/-- I-L, I-B. `freshMetaMarker` moves across equal hook-key slices (`move86`). -/
theorem freshMetaMarker_move (lw : GName) (P : BParams) (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (D S : Data) (he : hkData P D = hkData P S) :
    freshMetaMarker (GF := GF) lw D ⊢ freshMetaMarker lw S := by
  unfold freshMetaMarker
  iintro (%h | #HP)
  · ileft; ipureintro
    have heq := congrArg (fun d => GMap.lookup d (metaName, leasePrimaryClaimKeyBytes)) he
    simp only [hkData_lookup, hc, ↓reduceIte] at heq
    exact ⟨metaIs_of_hkData hP he h.1, heq.symm.trans h.2⟩
  · iright; iexact HP

/-- I-L, I-B. `freshMetaMarker` is preserved by `UnsafeSave` whenever the saved index is `0` or the
link `lw` has published (`save86`). -/
theorem freshMetaMarker_save (lw : GName) (D S : Data) (m : MetaCI) (k tm : w64)
    (hd : metaIs D m) (hs : metaIs S (metaAfterSave m k tm))
    (he : dget S metaName leasePrimaryClaimKeyBytes =
      dget D metaName leasePrimaryClaimKeyBytes) :
    freshMetaMarker (GF := GF) lw D ∗ (⌜(metaAfterSave m k tm).1 = W64 0⌝ ∨ latePublished lw) ⊢
      freshMetaMarker lw S := by
  unfold freshMetaMarker
  iintro ⟨(%h | #Hp), Hk⟩
  · icases Hk with (%hk | #Hp)
    · have hz : k = W64 0 := by
        by_cases hx : k = W64 0
        · exact hx
        rw [metaAfterSave, ite_eq_right hx] at hk; exact hk
      have hm : m = (W64 0, W64 0) := Prod.ext
        ((metaIdx_of_metaIs hd).symm.trans (metaIdx_of_metaIs h.1))
        ((metaTermOf_of_metaIs hd).symm.trans (metaTermOf_of_metaIs h.1))
      ileft; ipureintro
      exact ⟨by simpa only [metaAfterSave, hz, hm, ite_true] using hs, he.trans h.2⟩
    · iright; iexact Hp
  · iright; iexact Hp

/-- I-L, I-B. Guarded fresh batch-lock data family (`tm86`): `rtMeta` extended with
`freshMetaMarker lw D`, indexed by cluster `cl`, tag `r`, and late-slot name `lw`. -/
def freshRtMeta (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (m : MetaCI) : IProp GF :=
  iprop((∃ D : Data, hkOwn γ (hkData P D) ∗ ⌜metaIs D m⌝ ∗ metaCk π P D ∗
    metaRkOk cl π m (metaRaftTermOf D) ∗ dsRt cl r D ∗ freshMetaMarker lw D) ∗
    Ir ∗ srvLockQ π.q m.1 ∗ Q m.1)

theorem freshRtMeta_agree (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    {P : BParams} (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ ∗ metaCk π P st.S ∗
        metaRkOk cl π m (metaRaftTermOf st.S) ∗ dsRt cl r st.S ∗ freshMetaMarker lw st.S ∗
        Ir ∗ srvLockQ π.q m.1 ∗ Q m.1 := by
  iintro ⟨Hl, HT⟩
  iunfold freshRtMeta at HT
  icases HT with ⟨⟨%D, Hk, %hm, Hck, #Hrk, #Hd, #Hmk⟩, HIr⟩
  icases batchLocked_hk γ P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %he⟩
  have hs := metaIs_of_hkData hP he hm
  have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
  have hr := metaRaftTermOf_of_hkData hP he
  ihave #Hnew := dsRt_move cl r D st.S hi hr $$ Hd
  ihave #HmkS := freshMetaMarker_move lw P hP hc D st.S he $$ Hmk
  rw [he]
  iframe Hl Hk Hnew HmkS
  unfold metaCk
  rw [← hr, ← claimOfP_of_hkData he]
  iframe Hck Hrk HIr
  ipureintro; exact hs

theorem freshRtMeta_pack (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    {P : BParams} (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ metaTMR cl π γ P Ir Q m ∗ dsRt cl r st.S ∗ freshMetaMarker lw st.S ⊢
      batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m := by
  iintro ⟨Hl, HT, #Hd, #Hmk⟩
  icases metaTMR_agree cl π γ hP b st m Ir Q $$ [$Hl $HT] with ⟨Hl, Hhk, %Hm, Hck, #Hrk, HIr⟩
  iunfold freshRtMeta
  iframe Hl HIr
  iexists st.S
  iframe Hhk Hck Hrk Hd Hmk
  ipureintro; exact Hm

/-- I-L, I-B. Observation splitting for `freshRtMeta`: extracts both `dsRt` and `freshMetaMarker`
at `obsInX` (`obs86`). -/
theorem obs_freshRtMeta (cl : Cluster) (r : Option Nat) (lw : GName) (γ : ApplyNames) (π : ApplyPhys)
    (B : BNames) (P : BParams) (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    obsInX B P W (batchLockInv γ (freshRtMeta cl r lw π B P Ir Q)) S X ⊣⊢
      obsInX B P W (batchLockInv γ (metaTMR cl π B P Ir Q)) S X ∗ dsRt cl r S ∗ freshMetaMarker lw S := by
  unfold obsInX batchLockInv freshRtMeta
  simp only [metaTMR_unfold]
  constructor
  · iintro ⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk, #Hd, #Hm⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
    ihave #Hrt := dsRt_move cl r D S hi (metaRaftTermOf_of_hkData hP he) $$ Hd
    ihave #HmS := freshMetaMarker_move lw P hP hc D S he $$ Hm
    iframe HmS Hrt HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk
    ipureintro; exact hm
    iexact Hh
  · iintro ⟨⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩, #Hs, #Hm⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hm).trans (metaIdx_of_metaIs hs).symm
    ihave #Hd := dsRt_move cl r S D hi (metaRaftTermOf_of_hkData hP he).symm $$ Hs
    ihave #HmD := freshMetaMarker_move lw P hP hc S D he.symm $$ Hm
    iframe HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk Hd HmD
    ipureintro; exact hm
    iexact Hh

/-- I-L, I-B. Direct guarded claim law for `freshRtMeta` under `□ latePublished lw` (`claim86`). -/
theorem freshRtMeta_claimLaw_direct (cl : Cluster) (r : Option Nat) (lw : GName) :
    tmClaimLaw (GF := GF) (freshRtMeta cl r lw) (latePublished lw) := by
  intro π γB P Ir Q hP b st mm
  iintro ⟨#Hp, Hl, HT⟩
  iunfold freshRtMeta at HT
  icases HT with ⟨⟨%D, Hk, %hm, Hck, #Hrk, #Hd, -⟩, HIr⟩
  icases batchLocked_hk γB P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %he⟩
  have hs := metaIs_of_hkData hP he hm
  have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
  have hr := metaRaftTermOf_of_hkData hP he
  ihave #Hnew := dsRt_move cl r D st.S hi hr $$ Hd
  rw [he]
  iframe Hl Hk
  isplitr
  · ipureintro; exact hs
  isplitl [Hck]
  · unfold metaCk; rw [← hr, ← claimOfP_of_hkData he]; iexact Hck
  iintro %S1 Hhk %hm1 %hr1 Hck
  have hi1 := (metaIdx_of_metaIs hm1).trans (metaIdx_of_metaIs hs).symm
  ihave #Hd1 := dsRt_move cl r st.S S1 hi1 hr1 $$ Hnew
  iunfold freshRtMeta
  iframe HIr
  iexists S1
  iframe Hhk Hck Hd1
  isplitr
  · ipureintro; exact hm1
  isplitr
  · rw [hr1, hr]; iexact Hrk
  iunfold freshMetaMarker; iright; iexact Hp

/-- I-L, I-B. Guarded claim law for `freshRtMeta` preserving fixed backend-indexed `IrB`/`QB`. -/
theorem freshRtMeta_claimLaw (cl : Cluster) (r : Option Nat) (lw : GName)
    (IrB : BNames → IProp GF := fun _ => iprop(True))
    (QB : BNames → w64 → IProp GF := fun _ _ => iprop(True)) :
    tmClaimLaw (GF := GF)
      (fun π γB P _ _ => freshRtMeta cl r lw π γB P (IrB γB) (QB γB))
      (latePublished lw) := by
  intro π γB P _ _ hP b st mm
  exact freshRtMeta_claimLaw_direct cl r lw π γB P (IrB γB) (QB γB) hP b st mm

/-- I-L, I-B. Concrete guarded claim law instantiated at tag `none` for
`NewServer.wp_specFreshKSavedGuarded`. -/
theorem freshRtMeta_claimLaw_none
    (IrB : BNames → IProp GF := fun _ => iprop(True))
    (QB : BNames → w64 → IProp GF := fun _ _ => iprop(True)) :
    ∀ (cl : Cluster) (lw : GName),
      tmClaimLaw (GF := GF)
        (fun π γB P _ _ => freshRtMeta cl none lw π γB P (IrB γB) (QB γB))
        (iprop(∃ nm : SrvLate, latePub lw nm)) :=
  fun cl lw => freshRtMeta_claimLaw cl none lw IrB QB

/-- I-L, I-B. `srvHkcLaw` lifted to `freshRtMeta` via `obs_freshRtMeta`. -/
theorem srvHkcLaw_freshRt {Rw : TRow GF} (cl : Cluster) (r : Option Nat) (lw : GName)
    (γ : ApplyNames) (γB : BNames) (P : BParams) (W Ir : IProp GF) (Q : w64 → IProp GF)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hhkc : γ.ph.hkc = γB.hkc) (hwb : γ.ph.bwb = γB.wb) (hopn : γ.ph.bopn = γB.opn)
    (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ (⌜γ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl γ.m0.1 γ.m0.2) -∗
      hkcLaw γB P W (batchLockInv γ (freshRtMeta cl r lw γ.ph γB P Ir Q)) := by
  iintro #Hinv #Hc0
  ihave #Hlaw := srvHkcLaw (Rw := Rw) cl γ γB P W Ir Q hP hhkc hwb hopn (Lk := Lk) $$ Hinv Hc0
  iunfold hkcLaw at Hlaw
  iunfold hkcLaw
  iintro !> %C %S %X %R Hc Hobs HR #Hff
  have hobs := obs_freshRtMeta cl r lw γ γ.ph γB P hP hc W Ir Q S X
  icases hobs.1 $$ Hobs with ⟨Hobs, #Hds, #Hmk⟩
  imod Hlaw $$ %C %S %X %R Hc Hobs HR Hff with ⟨Hc, Hobs, HR⟩
  imodintro
  iframe Hc HR
  iapply hobs.2
  iframe Hobs Hds Hmk

/-- I-L, I-B. `snapCreateLawTM` instantiated at `freshRtMeta cl r lw` from initial `dsRt` and
`freshMetaMarker` witnesses. -/
theorem snap_createR_freshRt (cl : Cluster) (r : Option Nat) (lw : GName)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (W : IProp GF)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (hcP : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF := TLink.triv)
    (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True)) :
    dsRt (GF := GF) cl r D ∗ freshMetaMarker lw D ⊢
      snapCreateLawTM cl (freshRtMeta cl r lw) γA π0 P D W Lk Ir Q Pr := by
  iintro ⟨#Hds, #Hmk⟩ #HmS #Hpr #Hinv Hpend Hmt Hck HW HIr HQ HL %γB ⟨Hk, Hc, Hfr⟩
  ihave Hhc : hkcP (GF := GF) (futPhys π0 γB) π0.m0.1 $$ [Hc]
  · iunfold hkcP
    iunfold hkcOwn at Hc
    iexists hkData P D
    iframe Hc
    isplitr
    · ipureintro
      exact ⟨π0.m0, hkMetaIs_of_metaIs hP hm, Int.le_refl _, Int.le_refl _, fun _ => rfl⟩
    iunfold hkcRt; ileft; ipureintro; rw [hkRk_hkData hP]; exact hr
  ihave #HinvF : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk = consInv γA TRow.triv Lk from rfl]
    iexact Hinv
  ihave #Hlaw : hkcLaw (GF := GF) γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
      (freshRtMeta cl r lw (futPhys π0 γB) γB P (Ir γB) (Q γB))) $$ []
  · iapply srvHkcLaw_freshRt (Rw := TRow.triv) cl r lw (γA.withPh (futPhys π0 γB)) γB P W (Ir γB) (Q γB)
      hP hcP rfl rfl rfl (Lk := Lk) $$ HinvF Hpr
  icases ck_halves π0.ck _ $$ Hck with ⟨Hck1, Hck2⟩
  ispecialize HIr $$ %γB
  ispecialize HQ $$ %γB
  have hc : ciKeys P ∧ metaIs D (futPhys π0 γB).m0 ∧ metaRaftTermOf D = (futPhys π0 γB).rk0 ∧
      (futPhys π0 γB).bwb = γB.wb ∧ (futPhys π0 γB).bopn = γB.opn ∧ (futPhys π0 γB).hkc = γB.hkc :=
    ⟨hP, hm, hr, rfl, rfl, rfl⟩
  icases HmS $$ %(futPhys π0 γB) %γB %P %D %hc Hk Hfr with ⟨Hk, Hfr, HmB⟩
  ispecialize HmB $$ %(Ir γB) %(Q γB)
  ihave HTM : freshRtMeta (GF := GF) cl r lw (futPhys π0 γB) γB P (Ir γB) (Q γB) (m := π0.m0)
      $$ [Hk HIr HQ HL Hck1]
  · iunfold freshRtMeta
    iframe HIr HQ HL
    iexists D
    iunfold metaCk
    iunfold metaRkOk
    simp only [futPhys]
    iframe Hk Hck1 Hds Hmk
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hpr
    ileft; ipureintro; exact ⟨trivial, hr⟩
  imod ci_announce (Lk := Lk) γA (futPhys π0 γB) γB
      (freshRtMeta cl r lw (futPhys π0 γB) γB P (Ir γB) (Q γB)) π0.m0 rfl rfl rfl hrs
      $$ Hinv Hfr Hpend Hmt HTM Hhc with ⟨Hbl, Hcls, %j, %γc, Htc, #Hidx⟩
  imodintro
  iframe HW Hbl Hlaw
  iunfold snapOpenKR_TM
  iframe Hcls HmB Hck2
  iexists j, γc
  iframe Htc Hidx

/-! ### Hook certificate producer (`hook87` generalized to `srvPr ∗ Guard`, checked at `pr89`) -/

/-- I-L, I-B. Generalized `hook87`: for any additional guard `Guard : GMap GoString BktData → IProp GF`
paired with `srvPr` (including `pr89 = srvPr ∗ protect89`), committing at `writerLink (srvLink … lw)`
with `γ.ph.m0.1 = 0` certifies `ilCert` AND `(⌜m = 0⌝ ∨ latePublished lw)`. -/
theorem lkCertW_writer_pub (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γl lw : GName)
    (Guard : GMap GoString BktData → IProp GF) (hz : γ.ph.m0.1 = W64 0) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertW γ (writerLink (srvLink γr.raft.raft lw) γr k0 γl)
        (fun v => iprop(srvPr γr k0 γ.ph.ls v ∗ Guard v))
        (fun v m => iprop(ilCert γr k0 (uint.nat γ.ph.m0.1) v m ∗ (⌜m = W64 0⌝ ∨ latePublished lw))) := by
  iintro #Hlog
  ihave #HC := lkCertW_writer γ (srvLink γr.raft.raft lw) γr k0 γl $$ Hlog
  iunfold lkCertW at HC
  iunfold lkCertW
  iintro !> %v ⟨Hp, Hguard⟩
  ihave Hw := HC $$ %v Hp
  iunfold commitLkW at Hw
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  imod Hw $$ %s %m %hpd %hok %hge HL with ⟨HL, Hp, #Hc⟩
  imodintro; dsimp only
  unfold consLk
  simp only [writerLink, srvLink_IL]
  icases HL with (⟨Hb, Hl, %he⟩ | ⟨#He, ⟨%nm, #Hpub, Hrest⟩, Hi⟩)
  · have hm : m = γ.ph.m0.1 := by
      unfold commitOk at hok; rw [he] at hok; exact uint_Z_inj.mp (by omega)
    isplitl [Hb Hl]
    · ileft; iframe Hb Hl; ipureintro; exact he
    isplitl [Hp Hguard]
    · iframe Hp Hguard
    imodintro; iframe Hc; ileft; ipureintro; exact hm.trans hz
  · isplitl [Hrest Hi]
    · iright; iframe He Hi; iexists nm; iframe Hpub Hrest
    isplitl [Hp Hguard]
    · iframe Hp Hguard
    imodintro; iframe Hc; iright; iunfold latePublished; iexists nm; iexact Hpub

/-- I-L, I-B. One-shot completion marker (`cold89`/`hot89`/`protect89`/`pr89` from `Helping93.lean`)
recording completion of the initial rest image for the fresh commit proof. -/
abbrev freshRestCold (g : GName) : IProp GF := dghostVar g (DFrac.own (1 : Qp).half) false
abbrev freshRestHot (g : GName) : IProp GF := dghostVar g DFrac.discard true

def freshRestProtect (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (v : GMap GoString BktData) : IProp GF :=
  iprop(freshRestCold g ∨ (freshRestHot g ∗ (⌜restImgI γr k0 [] v⌝ ∨
    ∃ (nm : SrvLate) (n : Nat), latePub lw nm ∗ monoNatLbOwn ls n ∗ ⌜0 < n⌝)))

def freshRestPr (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (v : GMap GoString BktData) : IProp GF :=
  iprop(srvPr γr k0 ls v ∗ freshRestProtect γr k0 ls lw g v)

/-- I-L, I-B. Exact `hook87` instantiation at `freshRestPr` (`pr89`). -/
theorem lkCertW_writer_freshRestPr (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γl lw g : GName)
    (hz : γ.ph.m0.1 = W64 0) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertW γ (writerLink (srvLink γr.raft.raft lw) γr k0 γl)
        (freshRestPr γr k0 γ.ph.ls lw g)
        (fun v m => iprop(ilCert γr k0 (uint.nat γ.ph.m0.1) v m ∗ (⌜m = W64 0⌝ ∨ latePublished lw))) :=
  lkCertW_writer_pub γ γr k0 γl lw (freshRestProtect γr k0 γ.ph.ls lw g) hz

/-! ### Variant 1: Real `UnsafeSave` at untouched `ciSaved` (isolating `hRet` for retired saves) -/

section saveFresh
variable {gBoot : GName} {Rw : TRow GF} (cl : Cluster) (r : Option Nat) (lw : GName)

theorem ci_hook_runFresh (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHcPub : ∀ (v : GMap GoString BktData) (m : w64), Hc v m ⊢ ⌜m = W64 0⌝ ∨ latePublished lw)
    (hRet : applyRetired (GF := GF) γA ⊢ latePublished lw)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ freshMetaMarker lw S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗
          Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HPr, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  icases freshRtMeta_agree (Ir := Ir) (Q := Q) cl r lw γA.ph γ hP hc b st mm $$ [$Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, #Hmk, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod regd_mt_ge (Lk := Lk) γA mm.1 $$ Hinv Hreg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (ciSaved gBoot cl γA) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend HΦ HIr Hck HPr]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iunfold lkCertW at Hlc
  iapply (commit_save_auL (Rw := Rw) γA mm _ Lk (fun m => iprop(Pr (rbData P st.S) ∗ □ Hc (rbData P st.S) m))
    (Pr (rbData P st.S))) $$ Hinv Hmt Hpend Hreg HPr [Hlc]
  · iintro HX; iapply Hlc $$ %(rbData P st.S) HX
  iintro %k %s %Hmono %Hok Hmt Hpend - #Hkd HRc
  ihave ⟨HPr, #HHc⟩ : iprop(Pr (rbData P st.S) ∗
      □ (Hc (rbData P st.S) (if k = W64 0 then mm.1 else k) ∨ applyRetired γA)) $$ [HRc]
  · icases HRc with (⟨HPr, #HHc⟩ | ⟨HPr, #HHr⟩)
    · iframe HPr; imodintro; ileft; iexact HHc
    · iframe HPr; imodintro; iright; iexact HHr
  isplitr
  · ipureintro; exact Hmono
  isplitr
  · iintro !> %hne
    ihave #Hact := Hb $$ %(rbData P st.S) %k %hne []
    · isimp only [ite_eq_right hne] at HHc
      iexact HHc
    ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
      Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hact $Ht]
    ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
      [$Hpkg $Hsch $Hact $Ht]
    iframe Hw Hwr
  iintro %tm %rtm #HP #HrsP HTM
  ihave %hrs := applyRegdF_rs γA $$ HregF
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  have hrb : rbData P st'.S = rbData P st.S := Hm'.2.2.2.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  ihave #HP0 : iprop(⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact hz
    iunfold ciSaved at Hp
    iunfold ciSavedAt at Hp
    icases Hp with ⟨#Hp, -⟩
    iright; iintro !>; iexact Hp
  imod (hook_pairP (Lk := Lk) cl γA mm k tm rtm Hge Hmono) $$ Hinv Hreg Hmt HP0 with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    iunfold ciSaved at Hp
    iunfold ciSavedAt at Hp
    icases Hp with ⟨-, (⟨%hz, -⟩ | #Hc)⟩
    · ileft; ipureintro; exact Or.inr hz
    iright; iexact Hc
  ihave #Hmk' : freshMetaMarker (GF := GF) lw st'.S $$ []
  · iapply (freshMetaMarker_save lw st.S st'.S mm k tm Hmm Hm'.1 Hm'.2.2.1)
    iframe Hmk
    rw [metaAfterSave_fst]
    icases HHc with (#Hhc | #Hret)
    · iapply hHcPub; iexact Hhc
    · iright; iapply hRet; iexact Hret
  have hlow : uint.Z γA.ph.m0.1 ≤ uint.Z (metaAfterSave mm k tm).1 := by
    rw [metaAfterSave_fst]; split
    · exact Hge
    · next h => exact Int.le_trans Hge (Hmono h)
  ihave #HHk : iprop(□ Hk st'.S) $$ []
  · iapply (hHk st'.S (metaAfterSave mm k tm) Hm'.1 hlow)
    iframe Hrt Hmk'
    rw [metaAfterSave_fst, hrb]; iexact HHc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases freshRtMeta_pack cl r lw γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR $Hrt $Hmk']
    with ⟨Hl, HTMR⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HPr HHk
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend HregF
    isplitl [HTMR]
    · iexact HTMR
    iapply termOk_after_save $$ Htm Hkd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

end saveFresh

/-! ### Variant 2: `ciSavedFresh` (unconditional `UnsafeSave` + `hooksOk` + `etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh`) -/

/-- I-L, I-B. Fresh certified consistent-index predicate at registry/done names `(greg, gdn)`, matching
z4's `HookAt.ciKitOk` `CIPc` shape (`Cluster → GName → GName → w64 → w64 → w64 → IProp GF`):
`ciSavedAt g cl greg gdn` paired with `(⌜k = W64 0⌝ ∨ latePublished lw)`. -/
def ciSavedFreshAt (g lw : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) : IProp GF :=
  iprop(ciSavedAt g cl greg gdn k tm rt ∗ (⌜k = W64 0⌝ ∨ latePublished lw))

instance ciSavedFreshAt_persistent (g lw : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) :
    Persistent (ciSavedFreshAt (GF := GF) g lw cl greg gdn k tm rt) := by
  unfold ciSavedFreshAt; infer_instance

/-- I-L, I-B. Fresh certified consistent-index predicate at `ApplyNames` `γ` (definitionally equal to
`ciSavedFreshAt g lw cl γ.reg γ.dn`). Closes BOTH active and retired `UnsafeSave` on `freshRtMeta`
unconditionally without touching `consInv`, `bootRest`, `CommitSaveAuL`, or `savedHookQ`. -/
abbrev ciSavedFresh (g lw : GName) (cl : Cluster) (γ : ApplyNames) (k tm rt : w64) : IProp GF :=
  ciSavedFreshAt g lw cl γ.reg γ.dn k tm rt

theorem ciSavedFresh_withPh (g lw : GName) (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) :
    ciSavedFresh (GF := GF) g lw cl (γ.withPh π) = ciSavedFresh g lw cl γ := rfl

theorem next_entry_savedFreshAt (g lw : GName) (cl : Cluster) (greg gdn : GName) (i t rt : w64) :
    latePublished (GF := GF) lw ∗ srvCITriple cl i t rt ⊢ ciSavedFreshAt g lw cl greg gdn i t rt := by
  iintro ⟨#Hp, #Ht⟩
  iunfold ciSavedFreshAt
  iunfold ciSavedAt
  iunfold srvCITriple at Ht
  icases Ht with ⟨#Hpair, %hrt, #Hrt⟩
  isplitr
  · isplitr
    · iapply srvCIP_of_triple0 cl greg gdn i t rt
      iunfold srvCITriple0; iframe Hpair; ipureintro; exact hrt
    · iright; iexact Hrt
  · iright; iexact Hp

theorem next_entry_savedFresh (g lw : GName) (cl : Cluster) (γ : ApplyNames) (i t rt : w64) :
    latePublished (GF := GF) lw ∗ srvCITriple cl i t rt ⊢ ciSavedFresh g lw cl γ i t rt :=
  next_entry_savedFreshAt g lw cl γ.reg γ.dn i t rt

/-- I-L, I-B. Post-publication triple predicate for z4's `applyEntryNormal`/`apply`/`applyEntries`/`applyAll`
chain at `ciSavedFreshAt`: pairs `srvCITriple` with `latePublished lw`. -/
def freshCITriple (lw : GName) (cl : Cluster) (i t rt : w64) : IProp GF :=
  iprop(srvCITriple cl i t rt ∗ latePublished lw)

instance freshCITriple_persistent (lw : GName) (cl : Cluster) (i t rt : w64) :
    Persistent (freshCITriple (GF := GF) lw cl i t rt) := by
  unfold freshCITriple; infer_instance

/-- I-L, I-B. `srvLatePub` (already persistent in `srvBuiltGF` and `isServerM`) yields `latePublished`. -/
theorem srvLatePub_latePublished (lw : GName) (γr : ReadNames) (E : apply.AEnv GF) :
    srvLatePub (GF := GF) lw γr E ⊢ latePublished lw := by
  iintro #H
  iunfold srvLatePub at H
  icases H with ⟨%nm, #Hp, -⟩
  iunfold latePublished; iexists nm; iexact Hp

/-- I-L, I-B. `ciKitOk` for z4's `applyEntryNormal`/`apply`/`applyEntries` chain (`d07ea98deb3`) at
`ciSavedFreshAt g lw`, `freshCITriple lw`, and untouched `savedHookQ q`: zero edits to `savedHookQ` or `HookAt`. -/
theorem ciKitOk_savedFresh (g lw : GName) (q : Qp) :
    ciKitOk (GF := GF) q (ciSavedFreshAt g lw) (freshCITriple lw) (savedHookQ q) := by
  constructor
  · intro γ ci cl TM lw' f
    iintro #H
    iunfold savedHookQ at H
    iunfold hookAt
    iintro %st %i %t %rt %b %bl %rtx %nm %rv %nz %Φ !> ⟨HL, Hst, Happ, Hrt, Hbe, Hlh, %Hpre, #Htrip, %Hb, Hrd⟩ HΦ
    iunfold freshCITriple at Htrip
    icases Htrip with ⟨#Htr, -⟩
    ihave #Hh := H $$ %st %i %t %rt %b %bl %rtx %nm %rv %nz
    iapply Hh $$ [HL Hst Happ Hrt Hbe Hlh Hrd] HΦ
    iframe HL Hst Happ Hrt Hbe Hlh Htr Hrd
    ipureintro; exact ⟨Hpre, Hb⟩
  · intro cl greg gdn i t rt
    iintro #H
    iunfold freshCITriple at H
    icases H with ⟨#Ht, #Hp⟩
    iapply next_entry_savedFreshAt g lw cl greg gdn i t rt
    iframe Hp Ht

/-- I-L, I-B. Post-publication `ciTripKit` for z4's C3 `applyAll`/`run` (`a71c153e703`/`2eebb2763a0`) at
`freshCITriple lw`: combines `ciTripKit_saved` (from `rnMirrorA0`) with `srvLatePub lw γr E` (already `#Hlp`
in `srvBuiltGF`/`isServerM`), with no `γ`, `st`, or boot bound. -/
theorem ciTripKit_savedFresh (γn : RNNames GF) (rtm : w64) (m : Nat)
    (lw : GName) (γr : ReadNames) (E : apply.AEnv GF) :
    rnMirrorA0 γn rtm m ∗ srvLatePub lw γr E ⊢
      ciTripKit (freshCITriple lw γn.node.cl) γn.node.cl γn rtm := by
  iintro ⟨#Hmir, #Hlp⟩
  ihave #Hpub := srvLatePub_latePublished lw γr E $$ Hlp
  ihave #Hkit := ciTripKit_saved γn rtm m $$ Hmir
  iunfold ciTripKit at Hkit
  iunfold ciTripKit
  imodintro
  iintro %rt %n #Hr %hrt
  ihave #Hup' := Hkit $$ %rt %n Hr %hrt
  iunfold ciTripUpTo at Hup'
  iunfold ciTripUpTo
  imodintro
  iintro %i %hi
  ihave #Hat := Hup' $$ %i %hi
  iunfold ciTripAt at Hat
  iunfold ciTripAt
  iintro %t #Hp
  ihave #Ht := Hat $$ %t Hp
  iunfold freshCITriple
  iframe Ht Hpub

/-- I-L, I-B. Fresh-path D1 law (b) reload (`#7700650506`): combines `ciSaved_reload_rtOk` with
`srvLatePub_latePublished` (already `#HlpS` in `SnapApplyWalk`). -/
theorem ciSavedFreshAt_reload_rtOk (g lw : GName) (γn : RNNames GF) (greg gdn : GName) (j tI rt : w64)
    (n : Nat) (γr : ReadNames) (E : apply.AEnv GF) (hrt : rt ≠ W64 0) (hj : uint.nat j ≤ n) :
    □ srvCIPair (GF := GF) γn.node.cl j tI ∗ rnRtOk γn rt n ∗ srvLatePub lw γr E ⊢
      ciSavedFreshAt g lw γn.node.cl greg gdn j tI rt := by
  iintro ⟨#Hp, #Hr, #Hlp⟩
  iunfold ciSavedFreshAt
  isplitr
  · iapply (ciSaved_reload_rtOk g γn greg gdn j tI rt n hrt hj); iframe Hp Hr
  · iright; iapply (srvLatePub_latePublished lw γr E); iexact Hlp

/-- I-L, I-B. Projection from `ciSavedFreshAt` to `srvCIP` (discharges `hCP` for z4's C1/C2 callers). -/
theorem ciSavedFreshAt_srvCIP (g lw : GName) (cl : Cluster) (greg gdn : GName) (k t rt : w64) :
    ciSavedFreshAt (GF := GF) g lw cl greg gdn k t rt ⊢ srvCIP cl greg gdn k t rt := by
  iunfold ciSavedFreshAt
  iunfold ciSavedAt
  iintro ⟨⟨#H, -⟩, -⟩
  iexact H

/-- I-L, I-B. Fresh boot (`γ.m0.1 = 0`) load row for z4's C1/C2 `applyAll`/`run`: holds unconditionally for
any `st` and `rt` since `stLoaded γ st = st` when `γ.m0.1 = 0` (no `latePublished` needed). -/
theorem ciLoadSupC_savedFresh_zero (g lw : GName) (cl : Cluster) (γ : ApplyNames) (st : ApplyState)
    (rt : w64) (hz : γ.m0.1 = W64 0) :
    ⊢ ciLoadSupC (GF := GF) (ciSavedFreshAt g lw cl γ.reg γ.dn) cl γ st rt := by
  iapply (ciLoadSupC_of_loaded (ciSavedFreshAt g lw cl γ.reg γ.dn) cl γ st rt
    (stLoaded_self_of_k0 γ st (fun _ => hz)))

/-- I-L, I-B. `ciRaiseKit` for z4's C2 `applyAll`/`run` at `ciSavedFreshAt`: lifts `raise_saved` through the
`rtm`-independent `(⌜k = 0⌝ ∨ latePublished lw)` conjunct, consuming `bootSeal g opened`. -/
theorem ciRaiseKit_savedFresh (g lw : GName) (greg gdn : GName) (γn : RNNames GF)
    (rtm opened : w64) (ha0 : uint.Z opened ≤ (γn.a0.length : Int)) :
    bootSeal (GF := GF) g opened ⊢
      ciRaiseKit (GF := GF) (ciSavedFreshAt g lw γn.node.cl greg gdn) γn rtm := by
  iintro #Hseal
  iunfold ciRaiseKit
  imodintro
  iintro %r %n #Hready !> %k %t #Hp
  iunfold ciSavedFreshAt at Hp
  icases Hp with ⟨#Hsaved, #Hlp⟩
  iunfold ciSavedFreshAt
  iframe Hlp
  unfold rtMax; split
  · next hl =>
    iunfold rnRtOk at Hready
    icases Hready with ⟨-, (⟨%hz, -⟩ | ⟨%c, #Hc, -, %ha, -⟩)⟩
    · exfalso; have : 0 ≤ uint.Z rtm := by word
      have : uint.Z (W64 0) = 0 := by word
      rw [hz] at hl; omega
    have hr : r ≠ W64 0 := by word
    iunfold ciSavedAt at Hsaved
    icases Hsaved with ⟨#Hci, #Hr⟩
    iunfold srvCIP at Hci
    icases Hci with ⟨#Hpair, #Hboot⟩
    iunfold ciSavedAt
    isplitr
    · iunfold srvCIP; iframe Hpair; ileft; ipureintro; exact hr
    iright
    icases Hr with (⟨%hz, #Hlb⟩ | #Hr)
    · icases Hboot with (%hn | -)
      · exact False.elim (hn hz)
      iunfold bootSeal at Hseal
      ihave %hk := Hseal $$ %k Hlb
      iunfold srvRtCert; iexists c; iframe Hc; ipureintro; omega
    iunfold srvRtCert at Hr
    icases Hr with ⟨%j, #Hj, %hle⟩
    ihave #Hnew := committedAtTerm_mono_term γn.node.cl srvClusterN rtm r j c (by omega) $$ Hj Hc
    iunfold srvRtCert; iexists j; iframe Hnew; ipureintro; exact hle
  · iexact Hsaved

/-- I-L, I-B. Fresh-boot specialization of `ciRaiseKit_savedFresh` at `opened = 0` (no `ha0` side condition). -/
theorem ciRaiseKit_savedFresh_zero (g lw : GName) (greg gdn : GName) (γn : RNNames GF) (rtm : w64) :
    bootSeal (GF := GF) g (W64 0) ⊢
      ciRaiseKit (GF := GF) (ciSavedFreshAt g lw γn.node.cl greg gdn) γn rtm := by
  apply ciRaiseKit_savedFresh g lw greg gdn γn rtm (W64 0)
  have h0 : uint.Z (W64 0) = 0 := by word
  omega

/-- I-L, I-B. Fresh-path C3 mirror row (`applyResRL`'s `MirK`) pairing `savedMirK g` with `latePublished lw`. -/
def savedFreshMirK (g lw : GName) (γn : RNNames GF) (rt : w64) (n : Nat) : IProp GF :=
  iprop(savedMirK g γn rt n ∗ latePublished lw)

instance savedFreshMirK_persistent (g lw : GName) (γn : RNNames GF) (rt : w64) (n : Nat) :
    Persistent (savedFreshMirK (GF := GF) g lw γn rt n) := by
  unfold savedFreshMirK; infer_instance

/-- I-L, I-B. Fresh-boot seed for `savedFreshMirK` at `A = []`, `γn.a0 = []`, `γn.t0 = 0` from `bootSeal g 0`
and `srvLatePub lw γr E`. -/
theorem savedFreshMirK_seed_fresh (g lw : GName) (γn : RNNames GF) (γr : ReadNames) (E : apply.AEnv GF)
    (ha0 : γn.a0 = []) (ht0 : γn.t0 = W64 0) :
    rnLoopTok γn [] ∗ bootSeal g (W64 0) ∗ srvLatePub lw γr E ⊢
      rnLoopTok γn [] ∗ savedFreshMirK g lw γn (W64 0) 0 := by
  iintro ⟨Hloop, #Hseal, #Hlp⟩
  ihave #Hpub := srvLatePub_latePublished lw γr E $$ Hlp
  have hlen : γn.a0.length = 0 := by rw [ha0]; rfl
  have hpos : 0 < max ([] : List EntryModel).length γn.a0.length → γn.t0 ≠ W64 0 := by
    rw [hlen]; simp
  have h0 : uint.Z (W64 0) ≤ (γn.a0.length : Int) := by
    have : uint.Z (W64 0) = 0 := by word
    omega
  icases savedMirK_seed g γn [] (W64 0) hpos h0 $$ [Hloop] with ⟨Hloop, #Hmir⟩
  · iframe Hloop Hseal; ileft; ipureintro; exact hlen
  iframe Hloop
  iunfold savedFreshMirK
  rw [← ht0]
  iframe Hmir Hpub

/-- I-L, I-B. Fresh-path `run_job_body` `hKit` at `CIPc := ciSavedFreshAt g lw`, `Tripc := freshCITriple lw`. -/
theorem savedFreshMirK_kit (g lw : GName) (greg gdn : GName) (γn : RNNames GF) (rtm : w64) (n : Nat) :
    savedFreshMirK (GF := GF) g lw γn rtm n ⊢
      ciTripKit (freshCITriple lw γn.node.cl) γn.node.cl γn rtm ∗
      ciRaiseKit (ciSavedFreshAt g lw γn.node.cl greg gdn) γn rtm := by
  unfold savedFreshMirK
  iintro ⟨#Hm, #Hpub⟩
  iunfold savedMirK at Hm
  icases Hm with ⟨#Hmir, %opened, %ha0, #Hseal⟩
  isplitr
  · ihave #Hkit := ciTripKit_saved γn rtm n $$ Hmir
    iunfold ciTripKit at Hkit
    iunfold ciTripKit
    imodintro
    iintro %rt %m #Hr %hrt
    ihave #Hup := Hkit $$ %rt %m Hr %hrt
    iunfold ciTripUpTo at Hup
    iunfold ciTripUpTo
    imodintro
    iintro %i %hi
    ihave #Hat := Hup $$ %i %hi
    iunfold ciTripAt at Hat
    iunfold ciTripAt
    iintro %t #Hp
    ihave #Ht := Hat $$ %t Hp
    iunfold freshCITriple
    iframe Ht Hpub
  · iapply (ciRaiseKit_savedFresh g lw greg gdn γn rtm opened ha0); iexact Hseal

/-- I-L, I-B. Fresh-path `run_job_body` `hNext` preserving `savedFreshMirK`. -/
theorem savedFreshMirK_next (g lw : GName) (γn : RNNames GF) (old r : w64) (m n : Nat) :
    savedFreshMirK (GF := GF) g lw γn old m ∗ rnRtOk γn r n ⊢ savedFreshMirK g lw γn (rtMax old r) n := by
  unfold savedFreshMirK
  iintro ⟨⟨#Hm, #Hpub⟩, #Hr⟩
  ihave #Hm' := savedMirK_next g γn old r m n $$ [$Hm $Hr]
  iframe Hm' Hpub

/-- I-L, I-B. Loading an initial zero (`γ.m0.1 = 0`, unloaded `st.k = 0`) under `ciSavedFresh g lw cl γ`:
connects directly without requiring `latePublished lw`. -/
theorem wp_ci_get_unloaded_freshZero (g lw : GName) [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (qo : Option Qp) (γ : ApplyNames) (cl : Cluster) (ci : Loc) (b : GoInterface) (rt : w64) (st : ApplyState)
    (hp : st.pending = false) (hz : γ.m0.1 = W64 0) (hk0 : st.k = W64 0)
    (bl rtx : Loc) (nm : backend.DBNames) (rv : backend.RView)
    (hb : γ.rd = true → b = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl)
    (Lk : TLink GF) (hM : lkMoveK γ Lk iprop(True)) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSavedFresh g lw cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗
      token γ.pend ∗ rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv) -∗
      (applyThreadOpt γ qo (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗
        token γ.pend ∗ rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, Htok, Hrd⟩ HΦ
  iapply (wp_ci_unsafeGetOpt (Rw := TRow.triv) hU (ciSavedFresh g lw cl γ) qo γ ci b rt st hp bl rtx nm rv hb Lk hM)
    $$ [Hst Hbe Hrt Htok Hrd] HΦ
  iframe Hpkg Hci Hinv Hst Hbe Hrt Htok Hrd
  ileft; ipureintro; exact fun _ => hz

/-- I-L, I-B. First nonzero (and subsequent) `SetConsistentIndex` advance under `ciSavedFresh g lw cl γ`,
connecting `rnMirrorA0` + `srvLatePub` directly to `ciSavedFresh`. -/
theorem wp_ci_advance_fresh (g lw : GName) [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (qo : Option Qp) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64) (n : Nat)
    (hp : st.pending = false) (hle : uint.Z i ≤ uint.Z st.p) (hlt : uint.Z (ciEff γ st.k) < uint.Z i)
    (hk : uint.Z i ≤ (max n γn.a0.length : Int))
    (γr : ReadNames) (E : apply.AEnv GF)
    (Lk : TLink GF) (hL : lkStep γ Lk iprop(True) st { st with k := i }) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSavedFresh g lw γn.node.cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThreadOpt γ qo st ∗ ciRaftTerm γ.ci rt ∗
      rnMirrorA0 γn rt n ∗ srvCIPair γn.node.cl i t ∗ srvLatePub lw γr E) -∗
      (applyThreadOpt γ qo { st with k := i } -∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hrt, #Hmir, #Hp, #Hlp⟩ HΦ
  ihave #Htrip := rnMirrorA0_triple γn rt n i t hk $$ [$Hmir $Hp]
  ihave #Hpub := srvLatePub_latePublished lw γr E $$ Hlp
  iapply (wp_ci_advanceOpt (Rw := TRow.triv) hS (ciSavedFresh g lw γn.node.cl γ) qo γ ci st i t rt hp hle hlt Lk hL)
    $$ [Hst Hrt] HΦ
  iframe Hpkg Hci Hinv Hst Hrt
  iright; imodintro
  iapply next_entry_savedFresh g lw γn.node.cl γ i t rt
  iframe Hpub Htrip

/-- I-L, I-B. Real `EtcdServer.getTxPostLockInsideApplyHook` proof at `ciSavedFresh`: proves the exact
untouched `savedHookQ q` spec by extracting `latePublished lw` from `lendRead lw false` already in
`savedHookQ`'s precondition. -/
theorem etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh (g lw : GName) (q : Qp)
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (Lk : TLink GF)
    (hMove : lkMoveK γ Lk iprop(True))
    (hHook : ∀ (st : ApplyState) (i : w64), st.pending = false →
      lendRead lw false ∗ consLk γ Lk st ⊢ |==> (lendRead lw false ∗ consLk γ Lk { st with k := i, pending := true })) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerCI s γ ci cl TRow.triv Lk (fun _ _ => ciSavedFresh g lw cl γ) }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ savedHookQ q γ ci cl TM lw #fn }} := by
  wp_start as #Hsrv
  wp_alloc_auto
  wp_pures
  wp_alloc sp as Hsp
  ipersist Hsp
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; simp [func.nil]
  iunfold savedHookQ
  iintro %st %i %t %rt %b %bl %rtx %nm %rv %nz
  wp_start as ⟨HL, Hst, Happ, Hrt, Hbe, Hlh, %Hpre, #HP, %Hb, Hrd⟩
  obtain ⟨hp, hi, hlt, hce, hld⟩ := Hpre
  icases lendRead_latePublished lw false $$ Hlh with ⟨Hlh, #Hpub⟩
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold isServerCI at Hsrv
  icases Hsrv with ⟨#Hfld, #Hci, #Hinv, -⟩
  wp_auto
  wp_apply hA ci i t $$ [$Happ] as Happ
  (try wp_auto)
  iunfold batchLockInv at HL
  icases HL with ⟨%mm, Hmt, HTM, Htok, #Hreg⟩
  wp_apply_core (wp_ci_unsafeGetHook (Rw := TRow.triv) hU (ciSavedFresh g lw cl γ) q γ ci b rt st hp bl rtx nm rv nz Hb Lk hMove)
      $$ [Hst Hbe Hrt Htok Hrd] [HΦ Hmt HTM Happ Hlh applyingIdx applyingTerm]
  · iframe Hcipkg Hci Hinv Hst Hbe Hrt Htok Hrd
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrt, Htok, Hrd⟩
  (try wp_auto)
  wp_if_destruct
  · have hlst : (stLoaded γ st).pending = false ∧ i = (stLoaded γ st).p + 1 := by
      unfold stLoaded; split <;> exact ⟨hp, hi⟩
    wp_apply_core (wp_ci_hookSetQ (Rw := TRow.triv) hS (ciSavedFresh g lw cl γ) q γ ci (stLoaded γ st) i t rt hlst.1
        hlst.2 (by unfold stLoaded; split <;> exact hlt) Lk (lendRead lw false)
        (hHook (stLoaded γ st) i hlst.1)) $$ [Hst Htok Hrt Hlh] [HΦ Hmt HTM Happ Hbe Hrd]
    · iframe Hcipkg Hci Hinv Hst Htok Hrt Hlh
      iright; imodintro; iapply (next_entry_savedFresh g lw cl γ i t rt); iframe Hpub HP
    iintro Hst Hrt Hlh
    (try wp_auto)
    iapply HΦ
    iframe Happ Hbe Hrt Hlh Hrd
    isplitl [Hmt HTM]
    · iunfold hookDone; iexists mm; iframe; iexact Hreg
    have hw : { stLoaded γ st with k := i, pending := true } = { st with k := i, pending := true } := by
      unfold stLoaded; split <;> rfl
    rw [hw] at *
    iexact Hst
  · exfalso; exact Hif hce

section saveFreshCI
variable {gBoot : GName} {Rw : TRow GF} (cl : Cluster) (r : Option Nat) (lw : GName)

/-- I-L, I-B. Unconditional real `UnsafeSave` preservation for `freshRtMeta cl r lw` at
`ciSavedFresh gBoot lw cl γA` (covers BOTH active and retired saves with zero `hRet` premise). -/
theorem ci_hook_runFresh_ci (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ freshMetaMarker lw S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSavedFresh gBoot lw cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗
          Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HPr, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  icases freshRtMeta_agree (Ir := Ir) (Q := Q) cl r lw γA.ph γ hP hc b st mm $$ [$Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, #Hmk, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod regd_mt_ge (Lk := Lk) γA mm.1 $$ Hinv Hreg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (ciSavedFresh gBoot lw cl γA) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend HΦ HIr Hck HPr]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iunfold lkCertW at Hlc
  iapply (commit_save_auL (Rw := Rw) γA mm _ Lk (fun m => iprop(Pr (rbData P st.S) ∗ □ Hc (rbData P st.S) m))
    (Pr (rbData P st.S))) $$ Hinv Hmt Hpend Hreg HPr [Hlc]
  · iintro HX; iapply Hlc $$ %(rbData P st.S) HX
  iintro %k %s %Hmono %Hok Hmt Hpend - #Hkd HRc
  ihave ⟨HPr, #HHc⟩ : iprop(Pr (rbData P st.S) ∗
      □ (Hc (rbData P st.S) (if k = W64 0 then mm.1 else k) ∨ applyRetired γA)) $$ [HRc]
  · icases HRc with (⟨HPr, #HHc⟩ | ⟨HPr, #HHr⟩)
    · iframe HPr; imodintro; ileft; iexact HHc
    · iframe HPr; imodintro; iright; iexact HHr
  isplitr
  · ipureintro; exact Hmono
  isplitr
  · iintro !> %hne
    ihave #Hact := Hb $$ %(rbData P st.S) %k %hne []
    · isimp only [ite_eq_right hne] at HHc
      iexact HHc
    ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
      Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hact $Ht]
    ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
      [$Hpkg $Hsch $Hact $Ht]
    iframe Hw Hwr
  iintro %tm %rtm #HP #HrsP HTM
  ihave %hrs := applyRegdF_rs γA $$ HregF
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  have hrb : rbData P st'.S = rbData P st.S := Hm'.2.2.2.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  ihave #HP0 : iprop(⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact hz
    iunfold ciSavedFresh at Hp
    iunfold ciSavedFreshAt at Hp
    icases Hp with ⟨#Hp, -⟩
    iunfold ciSavedAt at Hp
    icases Hp with ⟨#Hp, -⟩
    iright; iintro !>; iexact Hp
  imod (hook_pairP (Lk := Lk) cl γA mm k tm rtm Hge Hmono) $$ Hinv Hreg Hmt HP0 with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    iunfold ciSavedFresh at Hp
    iunfold ciSavedFreshAt at Hp
    icases Hp with ⟨#Hp, -⟩
    iunfold ciSavedAt at Hp
    icases Hp with ⟨-, (⟨%hz, -⟩ | #Hc)⟩
    · ileft; ipureintro; exact Or.inr hz
    iright; iexact Hc
  ihave #Hmk' : freshMetaMarker (GF := GF) lw st'.S $$ []
  · iapply (freshMetaMarker_save lw st.S st'.S mm k tm Hmm Hm'.1 Hm'.2.2.1)
    iframe Hmk
    rw [metaAfterSave_fst]
    by_cases hk : k = W64 0
    · rw [ite_eq_left hk]
      by_cases hm0 : mm.1 = W64 0
      · ileft; ipureintro; exact hm0
      · iright
        iunfold freshMetaMarker at Hmk
        icases Hmk with (%hm82 | #Hp)
        · exfalso; exact hm0 ((metaIdx_of_metaIs Hmm).symm.trans (metaIdx_of_metaIs hm82.1))
        · iexact Hp
    · rw [ite_eq_right hk]
      icases HP with (%hz | #Hp)
      · exfalso; exact hk hz
      · iunfold ciSavedFresh at Hp
        iunfold ciSavedFreshAt at Hp
        icases Hp with ⟨-, (%hz | #Hpub)⟩
        · exfalso; exact hk hz
        · iright; iexact Hpub
  have hlow : uint.Z γA.ph.m0.1 ≤ uint.Z (metaAfterSave mm k tm).1 := by
    rw [metaAfterSave_fst]; split
    · exact Hge
    · next h => exact Int.le_trans Hge (Hmono h)
  ihave #HHk : iprop(□ Hk st'.S) $$ []
  · iapply (hHk st'.S (metaAfterSave mm k tm) Hm'.1 hlow)
    iframe Hrt Hmk'
    rw [metaAfterSave_fst, hrb]; iexact HHc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases freshRtMeta_pack cl r lw γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR $Hrt $Hmk']
    with ⟨Hl, HTMR⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HPr HHk
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend HregF
    isplitl [HTMR]
    · iexact HTMR
    iapply termOk_after_save $$ Htm Hkd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

theorem ci_saveFreshG_ci (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ freshMetaMarker lw S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSavedFresh gBoot lw cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  unfold storage.saveSpec
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, HPr, %Hpre, Hpay⟩ HΦ
  imod batchLockInv_resolve (Lk := Lk) γA (freshRtMeta cl r lw γA.ph γ P Ir Q) γ P b st stop m u
      $$ [$Hinv $Hrl] Hbl Hl Hpay with ⟨#Hreg, Hbl, Hl, Hpay⟩
  iapply (ci_hook_runFresh_ci (gBoot := gBoot) (Rw := Rw) cl r lw hSave hPut hUR hID hName hSafe
      γA ci γ P W Pk b t hP hc st Lk Ir Q hQ Pr Hc Hk hHk Pb) $$ [] [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HPr HHk Hpay
  ipureintro; exact hookSaveStep_of_run hH Hr

theorem ci_saveFresh_ci (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ freshMetaMarker lw S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (ciSavedFresh gBoot lw cl γA) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗ regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  iapply ci_saveFreshG_ci (gBoot := gBoot) (Rw := Rw) cl r lw hSave hPut hUR hID hName hSafe
    γA ci γ P W Pk b t hP hc hH Lk Ir Q hQ Pr Hc Hk hHk Pb
  iframe Hpkg Hsch Hcpkg Ht Hci Htp Hinv Hrl Hlc
  iintro !> %_ %_ %_ _; iexact Hb

end saveFreshCI

section hooksFreshCI
variable {gBoot : GName} {Rw : TRow GF}

/-- I-L, I-B. Unconditional `hooksOk` for `freshRtMeta cl prv lw` at `ciSavedFresh gBoot lw cl γA`. -/
theorem hooksOk_server_fresh_ci (prv : Option Nat) (lw : GName)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams)
    (W : backend.BNames → IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hH : storage.hooksParams P)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF)
    (Hc : backend.BNames → GMap GoString backend.BktData → w64 → IProp GF)
    (Hs Hk : backend.BNames → backend.Data → IProp GF)
    (hHs : ∀ (γB : backend.BNames) (S : backend.Data) (m : MetaCI), metaIs S m → uint.Z π0.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl prv S ∗ freshMetaMarker lw S ∗
        □ (Hc γB (backend.rbData P S) m.1 ∨ applyRetired (γA.withPh (futPhys π0 γB)))) : IProp GF) ⊢ □ Hs γB S)
    (hHk : ∀ (γB : backend.BNames) (st1 st' : backend.BSess), hookLastStep st1 st' →
      (iprop(□ Hs γB st1.S) : IProp GF) ⊢ □ Hk γB st'.S)
    (Lk : TLink GF := TLink.triv) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (hQ : ∀ γB : backend.BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) := by
      exact fun _ => metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (ciSavedFresh gBoot lw cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      □ (∀ γB : backend.BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (Pr γB) (Hc γB)) ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB))
          (freshRtMeta cl prv lw (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh) Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #Htp, #Hinv, #Hlc⟩
  iapply hooksOk_backendHooksR hOn P W _ bh _ lgh hH Pr Hs Hk hHk
  iframe Hspkg Hbpkg Hsch Hh
  iintro !> %γ %b %t Hb #Ht
  inext
  ihave #Hrl : regdOrLink (γA.withPh (futPhys π0 γ)) γ $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
  iapply ci_saveFresh_ci (gBoot := gBoot) (Rw := Rw) cl prv lw hSave hPut hUR hID hName hSafe
    (γA.withPh (futPhys π0 γ)) ci γ P (W γ) _ b t hP hc hH Lk (Ir γ) (Q γ) (hQ γ)
    (Pr γ) (Hc γ) (Hs γ) (hHs γ) (Pr γ)
  ihave #Hinv' : inv applyN (consInv (γA.withPh (futPhys π0 γ)) Rw Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γ)) Rw Lk = consInv γA Rw Lk from rfl]
    iexact Hinv
  ihave #Hlcγ := Hlc $$ %γ
  ihave #Hci' : isCI ci (γA.withPh (futPhys π0 γ)).ci (ciSavedFresh gBoot lw cl (γA.withPh (futPhys π0 γ))) $$ []
  · rw [ciSavedFresh_withPh gBoot lw cl γA (futPhys π0 γ), show (γA.withPh (futPhys π0 γ)).ci = γA.ci from rfl]
    iexact Hci
  iframe Hbpkg Hsch Hcpkg Hb Ht Hci' Htp Hinv' Hrl Hlcγ

/-- I-L, I-B. Concrete `hooksOk` producer at tag `none`, `freshRtMeta cl none lw`, `ciSavedFresh`,
`freshRestPr` (`pr89`), and `openSeedHk` (ordinary `srvHk` suffices for the zero-index fresh commit step). -/
theorem openSeed_hooksWriter_fresh_ci (lw γl g : GName)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (hz : π0.m0.1 = W64 0)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (ciSavedFresh gBoot lw γr.raft.raft.cl γA) ∗ srvTermPos γr.raft.raft.cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) ∗
      srvRaftLogInv γr.raft ⊢
      backend.hooksOk P (fun _ => W)
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB))
          (freshRtMeta γr.raft.raft.cl none lw (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun _ => freshRestPr γr k0 π0.ls lw g)
        (fun γB => seedSaved γr k0 γA π0 P γB none) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hlog⟩
  iapply (hooksOk_server_fresh_ci (gBoot := gBoot) (Rw := TRow.triv) none lw
    hOn hSave hPut hUR hID hName hSafe γr.raft.raft.cl γA π0 ci P (fun _ => W) bh lgh hP hc hH
    (fun _ => freshRestPr γr k0 π0.ls lw g)
    (fun _ v m => iprop(ilCert γr k0 (uint.nat π0.m0.1) v m ∗ (⌜m = W64 0⌝ ∨ latePublished lw)))
    (fun B => seedSaved γr k0 γA π0 P B none) (fun B => seedSaved γr k0 γA π0 P B none)
    (fun γB S m hm hle => by
      iintro ⟨#Hrt, -, #H⟩
      iapply (seedAtHook γr k0 γA π0 P γB none S m hm hle)
      iframe Hrt
      imodintro
      icases H with (⟨#Hil, -⟩ | #Hret)
      · ileft; iexact Hil
      · iright; iexact Hret)
    (fun γB st1 st' hs => seedSaved_last γr k0 γA π0 P hH γB none st1 st' hs)
    (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  iintro !> %γB
  iapply lkCertW_writer_freshRestPr (γA.withPh (futPhys π0 γB)) γr k0 γl lw g hz $$ Hlog

end hooksFreshCI

end defs
end Skel
end etcd_dist
end EtcdGrove
end Perennial

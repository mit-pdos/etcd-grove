/- Lean-first (no Rocq counterpart).
I-L, I-B, I-F. **`rtMeta`, real `UnsafeSave` (unchanged-index & raised-term), and hook observation**
(Slice B cut 1, #92 7693096177):
* `rtMeta`, `rtMeta_agree`, `rtMeta_pack`, `obs_rtMeta`, `commit_rtMeta`: wraps `metaTMR`'s batch-lock
  hook data with `dsRt cl r D` without modifying `metaTMR` (in the type reach of `bootstrap.wp_proof*`).
* `ci_hook_runRtHeld`, `hooks_rtHeld`, `rtHeld_release` carry the evidence obtained at save
  through an optional configuration write and return it to the mutex after commit.
* `ci_hook_runRt`, `ci_saveRtG`, `ci_saveRt`, `hooksOk_server_rt`, `openSeed_hooksWriter_rt`: real
  `consistentIndex.UnsafeSave.spec` proofs at `ciSaved gBoot cl γA` and `rtMeta`, preserving `dsRt`
  on both unchanged-index (`k = 0 ∨ rt = 0`) and changed-index (`k ≠ 0 ∧ rt ≠ 0`) saves.
* `seedSaved`, `seedSaved_last`, `seedAtHook`, `seedPkRt`, `openTag`, `openTag_seed`, `commit35_step`,
  `savedLast`, `commit35_registered`, `commit35_open`, `saved_restart_term_commit`: hook-observation
  and `kbStageB` commit laws over `rtMeta`.
* `wp_save_unchanged_and_raised`: end-to-end test confirming unchanged-index `UnsafeSave` before
  `SetRaftTerm` (`rt = 0`), followed by `wp_boot_setRaftTerm` (`0 → rt`), followed by unchanged-index
  `UnsafeSave` after `SetRaftTerm`, all preserving `dsRt` and `rtMeta`.

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BatchWrites
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.BornHkReal
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCluster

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
open mvcc.api srvApi

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- I-L, I-B. Same hook data and same batch-lock witness as `metaTMR`, carrying its `dsRt` certificate.
Leaves `metaTMR` untouched. -/
def rtMeta (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (m : MetaCI) : IProp GF :=
  iprop((∃ D : Data, hkOwn γ (hkData P D) ∗ ⌜metaIs D m⌝ ∗ metaCk π P D ∗
    metaRkOk cl π m (metaRaftTermOf D) ∗ dsRt cl r D) ∗ Ir ∗ srvLockQ π.q m.1 ∗ Q m.1)

theorem rtMeta_agree (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) {P : BParams}
    (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ rtMeta cl r π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ ∗ metaCk π P st.S ∗
        metaRkOk cl π m (metaRaftTermOf st.S) ∗ dsRt cl r st.S ∗ Ir ∗ srvLockQ π.q m.1 ∗ Q m.1 := by
  iintro ⟨Hl, HT⟩
  iunfold rtMeta at HT
  icases HT with ⟨⟨%D, Hk, %hm, Hck, #Hrk, #Hd⟩, HIr⟩
  icases batchLocked_hk γ P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %he⟩
  have hs := metaIs_of_hkData hP he hm
  have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
  have hr := metaRaftTermOf_of_hkData hP he
  ihave #Hnew := dsRt_move cl r D st.S hi hr $$ Hd
  rw [he]
  iframe Hl Hk Hnew
  unfold metaCk
  rw [← hr, ← claimOfP_of_hkData he]
  iframe Hck Hrk HIr
  ipureintro; exact hs

/-- I-L, I-B. (`#92 7696826517`, `7696846918`) **`rtMeta` satisfies `tmClaimLaw`** for any tag `r` and fixed
backend-indexed `IrB`/`QB` (preserving the caller's actual `IrB`/`QB` under `srvBeHookedAny_ofTM`). -/
theorem rtMeta_claimLaw (cl : Cluster) (r : Option Nat)
    (IrB : BNames → IProp GF := fun _ => iprop(True))
    (QB : BNames → w64 → IProp GF := fun _ _ => iprop(True)) :
    tmClaimLaw (GF := GF) (fun π γB P _ _ => rtMeta cl r π γB P (IrB γB) (QB γB)) := by
  intro π γB P Ir Q hP b st mm
  iintro ⟨-, H⟩
  icases rtMeta_agree cl r π γB hP b st mm (IrB γB) (QB γB) $$ H
    with ⟨Hlk, Hhk, %Hmm, HLck, #Hrk, #Hds, HIr, Hq, HQ⟩
  iframe Hlk Hhk HLck
  isplitr
  · ipureintro; exact Hmm
  iintro %S1 Hhk1 %Hm1 %Hr1 HLck1
  have hi := (metaIdx_of_metaIs Hm1).trans (metaIdx_of_metaIs Hmm).symm
  ihave #Hds1 := dsRt_move cl r st.S S1 hi Hr1 $$ Hds
  iunfold rtMeta
  isplitl [Hhk1 HLck1]
  · iexists S1
    iframe Hhk1 HLck1 Hds1
    isplitr
    · ipureintro; exact Hm1
    rw [Hr1]
    iexact Hrk
  · iframe HIr Hq HQ

/-- I-L, I-B. Direct 6-argument `tmClaimLaw (rtMeta cl r)` (forwarding caller's `Ir`/`Q`). -/
theorem rtMeta_claimLaw_direct (cl : Cluster) (r : Option Nat) :
    tmClaimLaw (GF := GF) (rtMeta cl r) := by
  intro π γB P Ir Q hP b st mm
  iintro ⟨-, H⟩
  icases rtMeta_agree cl r π γB hP b st mm Ir Q $$ H
    with ⟨Hlk, Hhk, %Hmm, HLck, #Hrk, #Hds, HIr, Hq, HQ⟩
  iframe Hlk Hhk HLck
  isplitr
  · ipureintro; exact Hmm
  iintro %S1 Hhk1 %Hm1 %Hr1 HLck1
  have hi := (metaIdx_of_metaIs Hm1).trans (metaIdx_of_metaIs Hmm).symm
  ihave #Hds1 := dsRt_move cl r st.S S1 hi Hr1 $$ Hds
  iunfold rtMeta
  isplitl [Hhk1 HLck1]
  · iexists S1
    iframe Hhk1 HLck1 Hds1
    isplitr
    · ipureintro; exact Hm1
    rw [Hr1]
    iexact Hrk
  · iframe HIr Hq HQ

theorem rtMeta_pack (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) {P : BParams}
    (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ metaTMR cl π γ P Ir Q m ∗ dsRt cl r st.S ⊢
      batchLocked γ P b st ∗ rtMeta cl r π γ P Ir Q m := by
  iintro ⟨Hl, HT, #Hd⟩
  icases metaTMR_agree cl π γ hP b st m Ir Q $$ [$Hl $HT] with ⟨Hl, Hhk, %Hm, Hck, #Hrk, HIr⟩
  iunfold rtMeta
  iframe Hl HIr
  iexists st.S
  iframe Hhk Hck Hrk Hd
  ipureintro; exact Hm

/-- I-L, I-B. Agreement between `rtMeta` and `hkOwn` giving `metaIs D0 mm` (for `BootstrapBackendVseSel`'s `Tie`). -/
theorem rtMeta_hkData_metaIs (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (mm : MetaCI) (D0 : Data) (hP : ciKeys P) :
    rtMeta (GF := GF) cl r π γ P Ir Q mm ∗ hkOwn γ (hkData P D0) ⊢
      rtMeta cl r π γ P Ir Q mm ∗ hkOwn γ (hkData P D0) ∗ ⌜metaIs D0 mm⌝ := by
  iintro ⟨HTM, Hhk⟩
  iunfold rtMeta at HTM
  icases HTM with ⟨⟨%S, Hhk', %hmS, Hck, #Hrk, #Hds⟩, HIrQ⟩
  iunfold hkOwn at Hhk Hhk'
  icombine Hhk Hhk' gives %hhk
  have hmD0 : metaIs D0 mm := metaIs_of_hkData hP hhk.2.symm hmS
  isplitl [HIrQ Hhk' Hck]
  · iunfold rtMeta
    iframe HIrQ
    iexists S
    iunfold hkOwn
    iframe Hhk' Hck Hrk Hds
    ipureintro; exact hmS
  isplitl [Hhk]
  · iunfold hkOwn; iexact Hhk
  · ipureintro; exact hmD0

/-- Use the two halves of the same hook data to extract `dsRt` at `obsInX`. -/
theorem obs_rtMeta (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys)
    (B : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    obsInX B P W (batchLockInv γ (rtMeta cl r π B P Ir Q)) S X ⊣⊢
      obsInX B P W (batchLockInv γ (metaTMR cl π B P Ir Q)) S X ∗ dsRt cl r S := by
  unfold obsInX batchLockInv rtMeta
  simp only [metaTMR_unfold]
  constructor
  · iintro ⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk, #Hd⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
    ihave #Hrt := dsRt_move cl r D S hi (metaRaftTermOf_of_hkData hP he) $$ Hd
    iframe Hrt HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk
    ipureintro; exact hm
    iexact Hh
  · iintro ⟨⟨HW, ⟨%m, Hmt, ⟨⟨%D, Hk, %hm, Hck, Hrk⟩, HIr⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩, #Hs⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree B.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hm).trans (metaIdx_of_metaIs hs).symm
    ihave #Hd := dsRt_move cl r S D hi (metaRaftTermOf_of_hkData hP he).symm $$ Hs
    iframe HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    iexists m
    iframe Hmt HIr Hpend
    iexists D
    iframe Hk Hck Hrk Hd
    ipureintro; exact hm
    iexact Hh

/-- I-L, I-B. `srvHkcLaw` at `rtMeta`: splits `dsRt` via `obs_rtMeta`, delegates to untouched `srvHkcLaw`,
and repacks `rtMeta`. -/
theorem srvHkcLaw_rt {Rw : TRow GF} (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (γB : BNames)
    (P : BParams) (W Ir : IProp GF) (Q : w64 → IProp GF) (hP : ciKeys P) (hhkc : γ.ph.hkc = γB.hkc)
    (hwb : γ.ph.bwb = γB.wb) (hopn : γ.ph.bopn = γB.opn) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ (⌜γ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl γ.m0.1 γ.m0.2) -∗
      hkcLaw γB P W (batchLockInv γ (rtMeta cl r γ.ph γB P Ir Q)) := by
  iintro #Hinv #Hc0
  ihave #Hlaw := srvHkcLaw (Rw := Rw) cl γ γB P W Ir Q hP hhkc hwb hopn (Lk := Lk) $$ Hinv Hc0
  iunfold hkcLaw at Hlaw
  iunfold hkcLaw
  iintro !> %C %S %X %R Hc Hobs HR #Hff
  have hobs := obs_rtMeta cl r γ γ.ph γB P hP W Ir Q S X
  icases hobs.1 $$ Hobs with ⟨Hobs, #Hds⟩
  imod Hlaw $$ %C %S %X %R Hc Hobs HR Hff with ⟨Hc, Hobs, HR⟩
  imodintro
  iframe Hc HR
  iapply hobs.2
  iframe Hobs Hds

/-- I-L, I-B. `snapCreateLawTM` instantiated at `rtMeta cl r` from an initial `dsRt cl r D` witness. -/
theorem snap_createR_rt (cl : Cluster) (r : Option Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (D : Data) (W : IProp GF) (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF := TLink.triv)
    (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True)) :
    dsRt (GF := GF) cl r D ⊢
      snapCreateLawTM cl (rtMeta cl r) γA π0 P D W Lk Ir Q Pr := by
  iintro #Hds #HmS #Hpr #Hinv Hpend Hmt Hck HW HIr HQ HL %γB ⟨Hk, Hc, Hfr⟩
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
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk = consInv γA TRow.triv Lk from rfl]; iexact Hinv
  ihave #Hlaw : hkcLaw (GF := GF) γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
      (rtMeta cl r (futPhys π0 γB) γB P (Ir γB) (Q γB))) $$ []
  · iapply srvHkcLaw_rt (Rw := TRow.triv) cl r (γA.withPh (futPhys π0 γB)) γB P W (Ir γB) (Q γB) hP rfl rfl rfl (Lk := Lk)
      $$ HinvF Hpr
  icases ck_halves π0.ck _ $$ Hck with ⟨Hck1, Hck2⟩
  ispecialize HIr $$ %γB
  ispecialize HQ $$ %γB
  have hc : ciKeys P ∧ metaIs D (futPhys π0 γB).m0 ∧ metaRaftTermOf D = (futPhys π0 γB).rk0 ∧
      (futPhys π0 γB).bwb = γB.wb ∧ (futPhys π0 γB).bopn = γB.opn ∧ (futPhys π0 γB).hkc = γB.hkc :=
    ⟨hP, hm, hr, rfl, rfl, rfl⟩
  icases HmS $$ %(futPhys π0 γB) %γB %P %D %hc Hk Hfr with ⟨Hk, Hfr, HmB⟩
  ispecialize HmB $$ %(Ir γB) %(Q γB)
  ihave HTM : rtMeta (GF := GF) cl r (futPhys π0 γB) γB P (Ir γB) (Q γB) (m := π0.m0) $$ [Hk HIr HQ HL Hck1]
  · iunfold rtMeta
    iframe HIr HQ HL
    iexists D
    iunfold metaCk
    iunfold metaRkOk
    simp only [futPhys]
    iframe Hk Hck1 Hds
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hpr
    ileft; ipureintro; exact ⟨trivial, hr⟩
  imod ci_announce (Lk := Lk) γA (futPhys π0 γB) γB (rtMeta cl r (futPhys π0 γB) γB P (Ir γB) (Q γB)) π0.m0 rfl rfl rfl hrs
    $$ Hinv Hfr Hpend Hmt HTM Hhc with ⟨Hbl, Hcls, %j, %γc, Htc, #Hidx⟩
  imodintro
  iframe HW Hbl Hlaw
  iunfold snapOpenKR_TM
  iframe Hcls HmB Hck2
  iexists j, γc
  iframe Htc Hidx

theorem commit_rtMeta (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys)
    (B : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    cmtLastLawR B P W (batchLockInv γ (metaTMR cl π B P Ir Q)) Pr KB Hk Last ⊢
    cmtLastLawR B P W (batchLockInv γ (rtMeta cl r π B P Ir Q)) Pr KB Hk Last := by
  unfold cmtLastLawR
  iintro #H !> %Dl %Dn %S %X HK Hlast Ho Hpr #Hh
  have he := obs_rtMeta cl r γ π B P hP W Ir Q S X
  icases he.1 $$ Ho with ⟨Ho, #Hrt⟩
  imod H $$ %Dl %Dn %S %X HK Hlast Ho Hpr Hh with ⟨HK, Hlast, Ho, Hpr⟩
  imodintro
  iframe HK Hlast Hpr
  iapply he.2
  iframe Ho Hrt

/-- Preserve provenance even if a save does not write either key. -/
def seedSaved (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys)
    (P : BParams) (B : BNames) (r : Option Nat) (S : Data) : IProp GF :=
  iprop(openSeedHk γr k0 γ π P B S ∗ dsRt γr.raft.raft.cl r S ∗
    ⌜uint.Z π.m0.1 ≤ uint.Z (metaIdx S)⌝)

instance seedSaved_persistent (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys)
    (P : BParams) (B : BNames) (r : Option Nat) (S : Data) :
    Persistent (seedSaved (GF := GF) γr k0 γ π P B r S) := by
  unfold seedSaved; infer_instance

theorem seedSaved_last (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (hH : storage.hooksParams P) (B : BNames) (r : Option Nat) (st st' : BSess) (hs : hookLastStep st st') :
    (iprop(□ seedSaved γr k0 γ π P B r st.S) : IProp GF) ⊢ □ seedSaved γr k0 γ π P B r st'.S := by
  have hi : metaIdx st'.S = metaIdx st.S := by
    rcases hs with rfl | ⟨vb, rfl⟩
    · rfl
    unfold metaIdx
    simp only [BSess.put]
    rw [dget_put]
    have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
    simp [hk]
  have ht : metaRaftTermOf st'.S = metaRaftTermOf st.S := by
    rcases hs with rfl | ⟨vb, rfl⟩
    · rfl
    exact metaRaftTermOf_put_other (S := st.S) (k := Perennial.EtcdGrove.schema.confStateKeyBytes) (v := vb) (by decide)
  iintro #H !>
  iunfold seedSaved at H
  icases H with ⟨#Hs, #Hrt, %hle⟩
  ihave #Hnew := openSeed_hHk γr k0 γ π P hH B st st' hs $$ []
  · iintro !>; iexact Hs
  ihave #Hrn := dsRt_move γr.raft.raft.cl r st.S st'.S hi ht $$ Hrt
  iunfold seedSaved
  iframe Hnew Hrn
  ipureintro; rwa [hi]

theorem seedAtHook (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (B : BNames) (r : Option Nat) (S : Data) (m : MetaCI) (hm : metaIs S m)
    (hle : uint.Z π.m0.1 ≤ uint.Z m.1) :
    (iprop(dsRt γr.raft.raft.cl r S ∗ □ (ilCert γr k0 (uint.nat π.m0.1) (rbData P S) m.1 ∨
      applyRetired (γ.withPh (futPhys π B)))) : IProp GF) ⊢ □ seedSaved γr k0 γ π P B r S := by
  iintro ⟨#Hrt, #Hhook⟩ !>
  ihave #Hk := openSeed_hHs γr k0 γ π P B S m hm $$ Hhook
  iunfold seedSaved
  iframe Hk Hrt
  ipureintro; rw [metaIdx_of_metaIs hm]; exact hle

abbrev seedPkRt (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (B : BNames) : IProp GF :=
  batchLockInv (γ.withPh (futPhys π B)) (rtMeta cl r (futPhys π B) B P (Ir B) (Q B))

/-! ### Real `UnsafeSave` at `ciSaved` and `rtMeta` (unchanged-index & changed-index) -/

section save
variable {gBoot : GName} {Rw : TRow GF} (cl : Cluster) (r : Option Nat)

/-- The batch gives the save hook I. At the exact index m the hook writes,
    the live writer returns J m for use through commit. -/
def lkCertHeld (γ : ApplyNames) (Lk : TLink GF) (Pr : GMap GoString BktData → IProp GF)
    (Hc : GMap GoString BktData → w64 → IProp GF) (I : IProp GF) (J : w64 → IProp GF) : IProp GF :=
  iprop(□ ∀ v, Pr v ∗ I -∗ commitLkW γ Lk (fun m => iprop(Pr v ∗ (□ Hc v m) ∗ J m)))

instance lkCertHeld_persistent (γ : ApplyNames) (Lk : TLink GF) (Pr : GMap GoString BktData → IProp GF)
    (Hc : GMap GoString BktData → w64 → IProp GF) (I : IProp GF) (J : w64 → IProp GF) :
    Persistent (lkCertHeld γ Lk Pr Hc I J) := by
  unfold lkCertHeld; infer_instance

/-- The lock and the link hold matching last-write shares. Combine their
bound with the log certificate at the same opening of the writer link.
This works for both the initial boot window and initialized images. -/
theorem lkCertHeld_of_writer (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (base : TLink GF) (hB : base.B = (srvLink γr.raft.raft lw).B)
    (Pr : Data → IProp GF) (Hc : Data → w64 → IProp GF) :
    let L := writeLink base
    lkCertW γ (writerLink L γr k0 γil) Pr Hc ⊢
      lkCertHeld γ (writerLink L γr k0 γil) Pr Hc
        (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) := by
  intro L
  iintro #HW
  iunfold lkCertW at HW
  unfold lkCertHeld batchWrites savedWrites
  iintro !> %v ⟨HPr, %e, Hf, Hguard⟩
  ihave Hc := HW $$ %v HPr
  iunfold commitLkW at Hc
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  ihave %hle : ⌜uint.Z e ≤ uint.Z m⌝ $$ [HL Hguard Hf]
  · iunfold consLk at HL
    isimp only [writerLink, L, writeLink, hB] at HL
    icases HL with (⟨⟨HB,-⟩,-⟩ | ⟨-,⟨-,He⟩,-⟩)
    · icases Hguard with (%h | ⟨%nm,#Hn⟩)
      · ipureintro; exact Int.le_trans h hge
      · iexfalso; iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hn $HB]
    iunfold lastWriteHalf at Hf He
    icombine Hf He gives %hag
    ipureintro; rw [hag.2]; exact hok.1
  imod Hc $$ %s %m %hpd %hok %hge HL with ⟨HL,HPr,#HC⟩
  imodintro; isplitl [HL]; · iexact HL
  isplitl [HPr]; · iexact HPr
  isplitr; · iexact HC
  iexists e; iframe Hf Hguard
  ipureintro; exact hle

theorem lkCertHeld_writer (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (base : TLink GF) (hB : base.B = (srvLink γr.raft.raft lw).B) :
    let L := writeLink base
    srvRaftLogInv γr.raft ⊢
      lkCertHeld γ (writerLink L γr k0 γil) (srvPr γr k0 γ.ph.ls) (ilCert γr k0 (uint.nat γ.ph.m0.1))
        (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) := by
  intro L
  iintro #Hlog
  iapply lkCertHeld_of_writer γ γr lw k0 γil base hB
  iapply lkCertW_writer γ L γr k0 γil $$ Hlog

def heldAt (γ : ApplyNames) (I : IProp GF) (J : w64 → IProp GF) (m : w64) : IProp GF :=
  iprop(J m ∨ (I ∗ applyRetired γ))

/-- I-L, I-B. Keep the live writer's evidence indexed by the actual saved index.
At a zero save this is the previous index. Retired generations retain I. The projection
from CIP is shared by the fresh and restart initializations. -/
theorem ci_hook_runRtHeld
    (cl : Cluster) (r : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (I : IProp GF) (J : w64 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertHeld γA Lk Pr Hc I J ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ I ∗ Pr (rbData P st.S) ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (fun mm => iprop(rtMeta cl r γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1)) ∗
          Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HI, HPr, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  icases rtMeta_agree cl r γA.ph γ hP b st mm Ir Q $$ [$Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, HIr⟩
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
  iapply (hSave ci γA.ci (CIP γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend HΦ HIr Hck HPr HI]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iunfold lkCertHeld at Hlc
  iapply (commit_save_auL (Rw := Rw) γA mm _ Lk
    (fun m => iprop(Pr (rbData P st.S) ∗ (□ Hc (rbData P st.S) m) ∗ J m))
    (iprop(Pr (rbData P st.S) ∗ I))) $$ Hinv Hmt Hpend Hreg [HPr HI] [Hlc]
  · iframe HPr HI
  · iintro HX; iapply Hlc $$ %(rbData P st.S) HX
  iintro %k %s %Hmono %Hok Hmt Hpend - #Hkd HRc
  ihave ⟨HPr, #HHc, Hheld⟩ : iprop(Pr (rbData P st.S) ∗
      (□ (Hc (rbData P st.S) (if k = W64 0 then mm.1 else k) ∨ applyRetired γA)) ∗
      heldAt γA I J (if k = W64 0 then mm.1 else k)) $$ [HRc]
  · icases HRc with (⟨HPr, #HHc, HJ⟩ | ⟨⟨HPr, HI⟩, #HHr⟩)
    · iframe HPr; isplitr [HJ]
      · imodintro; ileft; iexact HHc
      · iunfold heldAt; ileft; iexact HJ
    · iframe HPr; isplitr [HI]
      · imodintro; iright; iexact HHr
      · iunfold heldAt; iright; iframe HI HHr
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
    · iright; iintro !>
      ihave ⟨#Hsc, -⟩ := hCP γA.reg γA.dn k tm rtm $$ Hp
      iexact Hsc
  imod (hook_pairP (Lk := Lk) cl γA mm k tm rtm Hge Hmono) $$ Hinv Hreg Hmt HP0 with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    · ihave ⟨-, #Hcert⟩ := hCP γA.reg γA.dn k tm rtm $$ Hp
      icases Hcert with (%hz | #Hc)
      · ileft; ipureintro; exact Or.inr hz
      · iright; iexact Hc
  have hlow : uint.Z γA.ph.m0.1 ≤ uint.Z (metaAfterSave mm k tm).1 := by
    rw [metaAfterSave_fst]; split
    · exact Hge
    · next h => exact Int.le_trans Hge (Hmono h)
  ihave #HHk : iprop(□ Hk st'.S) $$ []
  · iapply (hHk st'.S (metaAfterSave mm k tm) Hm'.1 hlow)
    iframe Hrt
    rw [metaAfterSave_fst, hrb]; iexact HHc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases rtMeta_pack cl r γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR $Hrt] with ⟨Hl, HTMR⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HPr HHk
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend HregF
    isplitl [HTMR Hheld]
    · isplitl [HTMR]; · iexact HTMR
      rw [metaAfterSave_fst]; iexact Hheld
    iapply termOk_after_save $$ Htm Hkd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

theorem ci_hook_runRt (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HPr, %Hpre⟩ HΦ
  have hCP : ∀ greg gdn k tm rt, ciSavedAt (GF := GF) gBoot cl greg gdn k tm rt ⊢
      srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt) := by
    intro greg gdn k tm rt
    unfold ciSavedAt
    iintro ⟨Hsc, (⟨%hz, -⟩ | #Hcert)⟩
    · iframe Hsc; ileft; ipureintro; exact hz
    · iframe Hsc; iright; imodintro; iexact Hcert
  iapply (ci_hook_runRtHeld (Rw := Rw) cl r (ciSavedAt gBoot cl) hCP hSave hPut hUR hID hName hSafe
    γA ci γ P W Pk b t hP st Lk Ir Q hQ Pr Hc Hk hHk Pb iprop(True) (fun _ => iprop(True))) $$ []
    [Hl Hbl HPr]
  · have heq : ciSaved (GF := GF) gBoot cl γA = ciSavedAt gBoot cl γA.reg γA.dn := rfl
    isimp only [heq] at Hci
    iframe Hpkg Hsch Hcpkg Hb Ht Hci Htp Hinv Hreg
    iunfold lkCertHeld; iunfold lkCertW at Hlc
    iintro !> %v ⟨HPr,-⟩
    ihave HW := Hlc $$ %v HPr
    iapply commitLkW_wand $$ HW []
    iintro !> %m ⟨HPr, #Hc⟩
    iframe HPr Hc
  · iframe Hl Hbl HPr
    ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HPr HHk
  isplitl
  · iunfold batchLockInv at Hbl
    icases Hbl with ⟨%mm, Hmt, ⟨HTM,-⟩, Hrest⟩
    iunfold batchLockInv; iexists mm; iframe Hmt HTM Hrest
  · ipureintro; exact Hr

/-- I-L. Feed the ordinary batch to the hook as X and return the held batch as Y.
The save carries its metadata unchanged through the optional configuration write. -/
theorem hooks_rtHeld
    (cl : Cluster) (r : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specGH (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (I : IProp GF) (J : w64 → IProp GF)
    (bh lg : Loc) (R : IProp GF) (G H : Data → IProp GF)
    (hPost : ∀ st st1 st' : BSess, storage.saveAtZero st st1 → hookLastStep st1 st' →
      G st.S -∗ □ Hk st1.S -∗ (⌜st' = st1⌝ ∨ □ R) -∗ G st'.S ∗ □ H st'.S) :
    let Pk := batchLockInv γA (rtMeta cl r γA.ph γ P iprop(Ir ∗ I) Q)
    let Pkh := batchLockInv γA (fun mm => iprop(rtMeta cl r γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1))
    let ix : GoInterfaceOk := ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooksG R bh ix lg ∗ ▷ □ (□ R -∗ isBackend γ P W Pk b Pb) ∗
      ▷ □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertHeld γA Lk Pr Hc I J ⊢
      hooksSpecHG G γ P Pk Pkh iprop(True) b t (storage.hooksIface bh) Pr H := by
  intro Pk Pkh ix
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hdirty, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  ihave #Hs : ▷ storage.saveReq γ P iprop(True) b t ix Pk Pkh Pr Hk $$ []
  · inext
    unfold storage.saveReq
    iintro !> %st %stop %m %u %Φ !> ⟨Hl, -, Hbl, HPr, %Hpre, Hpay⟩ HΦ
    imod batchLockInv_resolve (Lk := Lk) γA (rtMeta cl r γA.ph γ P iprop(Ir ∗ I) Q) γ P b st stop m u $$ [$Hinv $Hrl] Hbl Hl Hpay
      with ⟨#Hreg, Hbl, Hl, Hpay⟩
    iapply (ci_hook_runRtHeld (Rw := Rw) cl r CIP hCP hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st Lk Ir Q hQ
        Pr Hc Hk hHk Pb I J) $$ []
      [Hl Hbl HPr]
    · iframe #
    · iunfold batchLockInv at Hbl
      icases Hbl with ⟨%mm, Hmt, HTM, Hrest⟩
      iunfold rtMeta at HTM
      icases HTM with ⟨Hkey, ⟨HIr, HI⟩, HQ⟩
      iframe Hl HI HPr
      isplitl
      · iunfold batchLockInv; iexists mm; iframe Hmt Hrest
        iunfold rtMeta; iframe Hkey HIr HQ
      ipureintro; exact Hpre
    iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
    iapply HΦ
    iexists st'
    iframe Hl Hbl HPr HHk Hpay
    ipureintro; exact hookSaveStep_of_run hH Hr
  unfold hooksSpecHG
  iright
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr; · ipureintro; exact ⟨rfl, Or.inl (by unfold go_etcd_io.etcd.server.v3.storage.BackendHooks.ty; rfl)⟩
  iintro !> %st %stop %m %u %Φ !> ⟨HG, Hl, HPk, HPr, %Hpre, Hpay⟩ HΦ
  iapply (hOn R γ P W Pk iprop(True) Pb Pr Hk b t bh ix lg st
      Pk Pkh stop m u hH) $$ [Hl HPk HPr Hpay]
  · iframe Hspkg Hbpkg Hsch Hh Hs Hdirty Ht Hl HPk HPr Hpay
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, -, HPkh, HPr, ⟨%st1, #HHs, %hz, Hd, %Hst1⟩, Hpay, %Hst⟩
  icases hPost st st1 st' hz Hst1 $$ HG HHs Hd with ⟨HG', #HHk⟩
  iapply HΦ
  iexists st'
  iframe HG' Hl HPkh HPr HHk Hpay
  ipureintro; exact Hst

/-- I-L. After commit, restore the ordinary batch in either generation. -/
theorem rtHeld_release (γA : ApplyNames) (γ : BNames) (P : BParams) (Ir : IProp GF)
    (Q : w64 → IProp GF) (I : IProp GF) (J : w64 → IProp GF) (hJ : ∀ m, J m ⊢ I) :
    batchLockInv γA (fun mm => iprop(rtMeta cl r γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1)) ⊢
      batchLockInv γA (rtMeta cl r γA.ph γ P iprop(Ir ∗ I) Q) := by
  unfold batchLockInv rtMeta heldAt
  iintro ⟨%mm, Hmt, ⟨⟨Hkey, HIr, HQ⟩, HJ⟩, Hrest⟩
  iexists mm
  iframe Hmt Hkey HIr HQ Hrest
  icases HJ with (HJ | ⟨HI,-⟩)
  · iapply hJ mm.1 $$ HJ
  · iexact HI

/-- The live lock used by hooks_rtHeld lends its last-write half to Apply.
The saved-index bound has already been discharged by rtHeld_release. -/
theorem rtMeta_batchWrites_access (γA : ApplyNames) (lw : GName) (γ : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (mm : MetaCI) :
    let I := batchWrites (GF := GF) lw γA.ph.q γA.ph.m0.1
    let TM := rtMeta cl r γA.ph γ P iprop(Ir ∗ I) Q
    TM mm ⊢ I ∗ (I -∗ TM mm) := by
  intro I TM
  unfold TM rtMeta
  iintro ⟨Hkey, ⟨HIr, HI⟩, HQ⟩
  iframe HI
  iintro HI
  iframe Hkey HIr HI HQ

theorem ci_saveRtG (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  unfold storage.saveSpec
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, HPr, %Hpre, Hpay⟩ HΦ
  imod batchLockInv_resolve (Lk := Lk) γA (rtMeta cl r γA.ph γ P Ir Q) γ P b st stop m u $$ [$Hinv $Hrl] Hbl Hl Hpay
    with ⟨#Hreg, Hbl, Hl, Hpay⟩
  iapply (ci_hook_runRt (gBoot := gBoot) (Rw := Rw) cl r hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st Lk Ir Q hQ
      Pr Hc Hk hHk Pb) $$ []
    [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HPr HHk Hpay
  ipureintro; exact hookSaveStep_of_run hH Hr

theorem ci_saveRt (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗
      inv applyN (consInv γA Rw Lk) ∗ regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  iapply ci_saveRtG (gBoot := gBoot) (Rw := Rw) cl r hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP hH Lk Ir Q hQ
    Pr Hc Hk hHk Pb
  iframe Hpkg Hsch Hcpkg Ht Hci Htp Hinv Hrl Hlc
  iintro !> %_ %_ %_ _; iexact Hb

end save

section hooks
variable {gBoot : GName} {Rw : TRow GF}

theorem hooksOk_server_rt (prv : Option Nat)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams)
    (W : backend.BNames → IProp GF) (bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF)
    (Hc : backend.BNames → GMap GoString backend.BktData → w64 → IProp GF)
    (Hs Hk : backend.BNames → backend.Data → IProp GF)
    (hHs : ∀ (γB : backend.BNames) (S : backend.Data) (m : MetaCI), metaIs S m → uint.Z π0.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl prv S ∗ □ (Hc γB (backend.rbData P S) m.1 ∨ applyRetired (γA.withPh (futPhys π0 γB)))) : IProp GF) ⊢ □ Hs γB S)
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
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      □ (∀ γB : backend.BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (Pr γB) (Hc γB)) ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (rtMeta cl prv (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh) Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #Htp, #Hinv, #Hlc⟩
  iapply hooksOk_backendHooksR hOn P W _ bh _ lgh hH Pr Hs Hk hHk
  iframe Hspkg Hbpkg Hsch Hh
  iintro !> %γ %b %t Hb #Ht
  inext
  ihave #Hrl : regdOrLink (γA.withPh (futPhys π0 γ)) γ $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
  iapply ci_saveRt (gBoot := gBoot) (Rw := Rw) cl prv hSave hPut hUR hID hName hSafe (γA.withPh (futPhys π0 γ)) ci γ P (W γ) _ b
    t hP hH Lk (Ir γ) (Q γ) (hQ γ) (Pr γ) (Hc γ) (Hs γ) (hHs γ) (Pr γ)
  ihave #Hinv' : inv applyN (consInv (γA.withPh (futPhys π0 γ)) Rw Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γ)) Rw Lk = consInv γA Rw Lk from rfl]; iexact Hinv
  ihave #Hlcγ := Hlc $$ %γ
  ihave #Hci' : isCI ci (γA.withPh (futPhys π0 γ)).ci (ciSaved gBoot cl (γA.withPh (futPhys π0 γ))) $$ []
  · rw [ciSaved_withPh gBoot cl γA (futPhys π0 γ), show (γA.withPh (futPhys π0 γ)).ci = γA.ci from rfl]; iexact Hci
  iframe Hbpkg Hsch Hcpkg Hb Ht Hci' Htp Hinv' Hrl Hlcγ

theorem openSeed_hooksWriter_rt (prv : Option Nat)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (ciSaved gBoot γr.raft.raft.cl γA) ∗ srvTermPos γr.raft.raft.cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) ∗ srvRaftLogInv γr.raft ⊢
      hooksOk P (fun _ => W) (seedPkRt γr.raft.raft.cl prv γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) (fun B => seedSaved γr k0 γA π0 P B prv) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hlog⟩
  ihave #Hcert := bootLinkCert_writer (srvLink γr.raft.raft lw) γr k0 γl $$ Hlog
  iunfold bootLinkCert at Hcert
  iapply (hooksOk_server_rt (gBoot := gBoot) (Rw := TRow.triv) prv hOn hSave hPut hUR hID hName hSafe γr.raft.raft.cl γA π0 ci P
    (fun _ => W) bh lgh hP hH (openSeedPr γr k0 π0) (fun _ => ilCert γr k0 (uint.nat π0.m0.1))
    (fun B => seedSaved γr k0 γA π0 P B prv) (fun B => seedSaved γr k0 γA π0 P B prv)
    (fun γB S m hm => seedAtHook γr k0 γA π0 P γB prv S m hm)
    (fun γB st1 st' hs => seedSaved_last γr k0 γA π0 P hH γB prv st1 st' hs) (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  iintro !> %γB
  iapply Hcert $$ %γA %π0 %γB

end hooks

/-! ### Hook observation at `rtMeta` (`openTag`, `commit35_*`, `saved_restart_term_commit`) -/

/-- Retain a rename exception only when the opened file actually names that positive index. -/
def openTag (r : Option Nat) (i : Nat) : Option Nat :=
  if r = some i ∧ 0 < i then some i else none

theorem openTag_seed (cl : Cluster) (r : Option Nat) (D : Data) :
    dsRt (GF := GF) cl r D ⊢ dsRt cl (openTag r (uint.nat (metaIdx D))) D := by
  unfold dsRt
  iintro (%hz | Ht | %he)
  · ileft; ipureintro; exact hz
  · iright; ileft; iexact Ht
  by_cases hp : 0 < uint.nat (metaIdx D)
  · iright; iright; ipureintro; exact ite_eq_left ⟨he, hp⟩
  ileft; ipureintro; word

theorem commit35_step (c : DataNU) (γc γb : GName) (r : Option Nat) (i : Nat) (Dl Dn S : Data)
    (hb : i ≤ uint.nat (metaIdx Dn)) (hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)) :
    bootClosed (GF := GF) γb -∗ kbStageB c γc γb r Dl Dn -∗
      dbCertS c.γ (openTag r i) S ==∗ kbStageB c γc γb r (if S = Dn then Dl else Dn) S := by
  iintro #Hcl HK #Hs
  by_cases he : S = Dn
  · subst S; simp only [ite_true]; imodintro; iexact HK
  rw [ite_eq_right he]
  iunfold dbCertS at Hs
  icases Hs with ⟨#Hi, #Hm, #Ht⟩
  by_cases ht : r = some i ∧ 0 < i
  · have hr := ht.1
    subst r
    iapply kbStageB_step_snapshot c γc γb i Dl Dn S ht.2 hb hle $$ HK Hi Hm []
    iintro %hlt
    iunfold dsRt at Ht
    iunfold dsRt
    icases Ht with (%hz | Ht | %heq)
    · ileft; ipureintro; exact hz
    · iright; ileft; iexact Ht
    rw [openTag, ite_eq_left ht] at heq
    exact absurd (Option.some.inj heq) (Nat.ne_of_lt hlt)
  isimp only [openTag, ite_eq_right ht] at Ht
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hcap⟩
  iunfold bootClosed at Hcl
  ihave %hn := monoNatLbOwn_valid γb _ n 3 $$ Ha Hcl
  iapply kbStageB_step_at c γc γb r Dl Dn S n hpre (by intro; omega) $$ Ha HK Hcap []
  iapply dbCertP_commitStep c.γ _ Dn S hle
  iunfold dbCertP
  iframe Hm Ht
  ileft; iexact Hi

def savedLast (γq : GName) (i : Nat) (D : Data) : IProp GF :=
  iprop(srvFloorLast γq D ∗ ⌜i ≤ uint.nat (metaIdx D)⌝)

instance savedLast_timeless (γq : GName) (i : Nat) (D : Data) :
    Timeless (savedLast (GF := GF) γq i D) := by unfold savedLast; infer_instance

theorem commit35_registered (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb ρ : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF)
    (Lk : TLink GF) (q : Qp) (i : Nat) (H : Data → IProp GF)
    (hz : ∀ S : Data, i ≤ uint.nat (metaIdx S) → H S ⊢
      srvHk γr k0 i bk.P S ∗ ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝) :
    let T := fun m => iprop(Q m ∗ heldWriter γr π bk m)
    let Pk := batchLockInv (γ.withPh π) (rtMeta γr.raft.raft.cl (openTag r i) π bk.γB bk.P Ir T)
    srvRaftLogInv γr.raft ∗ bootClosed γb ∗ inv applyN (consInv (γ.withPh π) TRow.triv Lk) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr (pendingKB c γc γb ρ r γ π q)
        (fun S => iprop(H S ∨ applyRetired (γ.withPh π))) (savedLast π.q i) := by
  intro T Pk
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hcm : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hcm p ⟨h, e⟩⟩
  have hcl : γr.raft.raft.cl = c.γ.cl := by rw [hc]
  unfold cmtLastLawR
  iintro ⟨#HL, #Hcl, #Hi⟩ !> %Dl %Dn %S %X HK Hlast Ho Hpr #Hhook
  iunfold savedLast at Hlast
  icases Hlast with ⟨Hlast, %hb⟩
  have ht := obs_rtMeta γr.raft.raft.cl (openTag r i) (γ.withPh π) π bk.γB bk.P hP (mvccW bk.gx) Ir T S X
  icases ht.1 $$ Ho with ⟨Ho, #Hrt⟩
  icases obsInX_floorLast γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir T Dn S X $$ [Ho Hlast]
    with ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  have hs := Nat.le_trans hb hle
  ihave Hnext : savedLast π.q i S $$ []
  · iunfold savedLast; iframe Hnew; ipureintro; exact hs
  iunfold pendingKB at HK
  icases HK with (#Hret | ⟨HG, HK⟩)
  · imodintro
    iframe Hnext Hpr
    isplitr [Ho]
    · iunfold pendingKB; ileft; iexact Hret
    iapply ht.2; iframe Ho Hrt
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  iunfold pendingGuard at HG
  imod writer_pending_hook (γ.withPh π) TRow.triv Lk (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir T)
    (H S) _ hF q $$ Hi HG Hb Hhook with ⟨HG, Hb, HH⟩
  icases hz S hs $$ HH with ⟨#Hk, %hzero⟩
  have he := obsInX_held γr.raft.raft.cl γ π bk hP Ir Q (heldWriter γr π bk) S X
  ihave Hobs : obsInX bk.γB bk.P (mvccW bk.gx)
      (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir T)) S X $$ [Hw Hb Hrest]
  · iunfold obsInX
    isplitl [Hw]; · iexact Hw
    isplitl [Hb]; · iexact Hb
    iexact Hrest
  icases he.1 $$ Hobs with ⟨Ho, Hreg⟩
  imod heldWriter_rows Hp Hr Hc γr k0 γ π bk Ir Q path hns hP S X hzero $$ Ho Hreg
    with ⟨Ho, Hreg, Hrows⟩
  ihave #Himg := hkSavedRows_image c.γ γr k0 i bk.P S hp hc hpin $$ [$HL $Hk $Hrows]
  imod srvHk_conf γr k0 i bk.P S hp hpin.1 bk.γB path hns $$ [$HL $Hk] with Hconf
  ihave #Hcert : dbCertS c.γ (openTag r i) S $$ [Hconf]
  · iunfold dbCertS
    iframe Himg
    rw [← hcl]
    iframe Hconf Hrt
  imod commit35_step c γc γb r i Dl Dn S hb hle $$ Hcl HK Hcert with HK
  imodintro
  iframe Hnext Hpr
  isplitl [HK HG]
  · iunfold pendingKB; iright; iunfold pendingGuard; iframe HG HK
  iapply ht.2
  iframe Hrt
  iapply he.2
  iframe Ho Hreg

theorem commit35_open (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π0 : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb ρ : GName) (r : Option Nat) (Lk : TLink GF) (q : Qp)
    (i0 : Fs.Ino) (gic gout γt : GName) (D : Data) (hm : metaIs D π0.m0) (hi : 0 < uint.nat (metaIdx D)) :
    let π := futPhys π0 bk.γB
    let T := fun m => iprop(Q m ∗ heldWriter γr π bk m)
    let Pk := batchLockInv (γ.withPh π)
      (rtMeta γr.raft.raft.cl (openTag r (uint.nat (metaIdx D))) π bk.γB bk.P Ir T)
    srvRaftLogInv γr.raft ∗ bootClosed γb ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      srvLockQ π0.q π0.m0.1 ⊢ srvLockQ π0.q π0.m0.1 ∗
        kbIcMR bk.P (fun _ => mvccW bk.gx) (fun _ => Pk)
          ((pendingMd c γc γb ρ r γ π0 q gic gout γt).at i0) bk.γB D
          (openSeedPr γr k0 π0 bk.γB) (openSeedHk γr k0 γ π0 bk.P bk.γB) := by
  intro π T Pk
  iintro ⟨#HL, #Hb, #Hi, Hq⟩
  ihave ⟨Hq, #Hlast⟩ := srvFloor_open π0.q D π0.m0 hm $$ Hq
  iframe Hq
  isimp only [pendingMd, BModeF.at, kbIcMR]
  iexists savedLast π0.q (uint.nat (metaIdx D))
  isplitr; · ipureintro; intro; infer_instance
  isplitr; · iunfold savedLast; iframe Hlast; ipureintro; exact Nat.le_refl _
  iintro !> ⟨%path, %hns⟩
  have hz (S : Data) (hs : uint.nat (metaIdx D) ≤ uint.nat (metaIdx S)) :
      srvHk (GF := GF) γr k0 (uint.nat π0.m0.1) bk.P S ⊢
        srvHk γr k0 (uint.nat (metaIdx D)) bk.P S ∗ ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝ := by
    rw [metaIdx_of_metaIs hm]
    iintro H; iframe H; ipureintro; intro; omega
  have law := commit35_registered Hp Hr Hc γr k0 γ π bk Ir Q path hns hP hp c hc hpin γc γb ρ r
    (openSeedPr γr k0 π0 bk.γB) Lk q (uint.nat (metaIdx D)) (srvHk γr k0 (uint.nat π0.m0.1) bk.P) hz
  rw [show consInv (GF := GF) (γ.withPh π) TRow.triv Lk = consInv γ TRow.triv Lk from rfl] at law
  ihave #Hlaw := law $$ [$HL $Hb $Hi]
  iapply cmtLastLawRLC_of_cmtLastLawR
  iExactEq Hlaw; rfl

/-- End-to-end unchanged-index & raised-term confirmation:
1. Before `SetRaftTerm` (`rt = 0`), an unchanged-index `UnsafeSave` preserves `rtMeta` and `dsRt`.
2. `wp_boot_setRaftTerm` raises `ciRaftTerm` from `0` to `rt` using `walR.rows.law`'s `srvRtCert`
   and `bootSeal`.
3. After `SetRaftTerm` (with the stored CI index unchanged), a subsequent `UnsafeSave` still
   preserves `rtMeta` and `dsRt` (via `ciSaved`'s upgraded `srvRtCert`). -/
theorem wp_save_unchanged_and_raised (gBoot : GName)
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (r : Option Nat) (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams)
    (W Pk : IProp GF) (b t : Loc) (hP : ciKeys P) (st : BSess) (Lk : TLink GF)
    (Ir : IProp GF) (Q : w64 → IProp GF)
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b))
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF)
    (opened rt : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA TRow.triv Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ∗
      srvRtCert cl opened rt ∗ bootSeal gBoot opened ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st.S) ∗
          ciRaftTerm γA.ci (W64 0) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool),
          batchLocked γ P b st' ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗
          dsRt cl r st'.S ∗
          WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm")) (Val #rt))
          {{ v1, ciRaftTerm γA.ci rt ∗
            (batchLocked γ P b st' ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗
              Pr (rbData P st'.S) ∗ ⌜hookPre P st'⌝ -∗
              WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
                (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
              {{ v2, ∃ (st'' : BSess) (ui2 ut2 ur2 : Bool),
                  batchLocked γ P b st'' ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗
                  Pr (rbData P st''.S) ∗ dsRt cl r st''.S }}) }} }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc, #Hcert, #Hseal⟩
    %Φ ⟨Hl, Hbl, HPr, Hrt0, %Hpre⟩ HΦ
  have hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ dsRt cl r S := by
    intro S _ _ _; iintro ⟨#Hds, -⟩; iintro !>; iexact Hds
  iapply (ci_hook_runRt (gBoot := gBoot) (Rw := TRow.triv) cl r hSave hPut hUR hID hName hSafe
      γA ci γ P W Pk b t hP st Lk Ir Q hQ Pr Hc (dsRt cl r) hHk) $$ [] [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #Hds1, -⟩
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl Hbl HPr Hds1
  iapply (wp_boot_setRaftTerm gBoot hSRT cl γA ci opened rt) $$ [Hrt0]
  · iframe Hcpkg Hci Hrt0 Hcert Hseal
  iintro !> Hrt1
  iframe Hrt1
  iintro ⟨Hl, Hbl, HPr, %Hpre'⟩
  iapply (ci_hook_runRt (gBoot := gBoot) (Rw := TRow.triv) cl r hSave hPut hUR hID hName hSafe
      γA ci γ P W Pk b t hP st' Lk Ir Q hQ Pr Hc (dsRt cl r) hHk) $$ [] [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre'
  iintro !> ⟨%st'', %ui2, %ut2, %ur2, Hl, Hbl, HPr, #Hds2, -⟩
  iexists st'', ui2, ut2, ur2
  iframe Hl Hbl HPr Hds2

/-! ### Stronger restart rest-bucket predicate (`srvPrI`, `ilCertI`, `lkCertW_writerI`, `openSeed_hooksWriter_rtI`)
Excludes the first-start `bootWinOk` disjunct so that `uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S`
holds directly at observed buckets via `rbData_real_lookup`, leaving `writerLink` and `srvPr` untouched. -/

/-- I-L. Restart rest-bucket invariant (`srvPr` without the first-start `bootWinOk` arm): every committed
prefix `A` (including `A = []`) satisfies `restImgI γr k0 A v`. -/
def srvPrI (γr : ReadNames) (k0 : Nat) (γls : GName) (v : GMap GoString BktData) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γr.raft A ∗ monoNatAuthOwn γls (1 : Qp).half A.length ∗
    ⌜restImgI γr k0 A v⌝)

/-- Every restart image has a recorded auth revision. -/
theorem srvPrI_ne_true (γr : ReadNames) (k0 : Nat) (γls : GName) :
    ⊢ (⌜srvPrI (GF := GF) γr k0 γls ≠ (fun _ => iprop(True))⌝ : IProp GF) := by
  by_cases h : srvPrI (GF := GF) γr k0 γls = (fun _ => iprop(True))
  · ihave H : srvPrI (GF := GF) γr k0 γls ∅ $$ []
    · rw [h]; itrivial
    iunfold srvPrI at H
    icases H with ⟨%A, -, -, %hi⟩
    have hr := hi.2.1.2.2.1
    simp [authDataOf] at hr
  ipureintro; exact h

theorem srvPrI_ne_trivial (γr : ReadNames) (k0 : Nat) (γls : GName) (d : mvcc.KBReal) :
    ⊢ (⌜(fun _ : mvcc.KBReal => srvPrI (GF := GF) γr k0 γls) ≠ (fun _ _ => iprop(True))⌝ : IProp GF) := by
  ihave %hne := srvPrI_ne_true (GF := GF) γr k0 γls
  ipureintro; exact fun h => hne (congrFun h d)

theorem srvPrI_to_srvPr (γr : ReadNames) (k0 : Nat) (γls : GName) (v : GMap GoString BktData) :
    srvPrI (GF := GF) γr k0 γls v ⊢ srvPr γr k0 γls v := by
  unfold srvPrI srvPr
  iintro ⟨%A, #HA, Hn, %hI⟩
  iexists A; iframe HA Hn; ipureintro; exact Or.inl hI

theorem srvPrI_congr (γr : ReadNames) (k0 : Nat) (γls : GName) (v v' : GMap GoString BktData)
    (h : ∀ n ∈ mvcc.restBuckets, v'.lookup n = v.lookup n) :
    srvPrI (GF := GF) γr k0 γls v ⊢ srvPrI γr k0 γls v' := by
  unfold srvPrI
  iintro ⟨%A, #HA, Hn, %hI⟩
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hI
  iexists A; iframe HA Hn
  ipureintro
  refine ⟨⟨f, hf, fun n hn hna => (h n hn).trans (hD n hn hna)⟩, ?_⟩
  have hdo : authDataOf v' = authDataOf v := by
    unfold authDataOf
    rw [h go!"auth" (by decide), h go!"authUsers" (by decide), h go!"authRoles" (by decide)]
  unfold authBucketsAt at ha ⊢
  rw [hdo]; exact ha

theorem srvPrI_rbUpdS (γr : ReadNames) (k0 : Nat) (γls : GName)
    (sel : GoString → Prop) (bk bk' : GMap GoString BktData)
    (h : ∀ n ∈ mvcc.restBuckets, sel n → bk'.lookup n = bk.lookup n) :
    ⊢ backend.rbUpdS (GF := GF) (srvPrI γr k0 γls) sel bk bk' := by
  iunfold backend.rbUpdS
  iintro %v %v' %h0 %h1 %hoff Hp
  imodintro
  iapply srvPrI_congr γr k0 γls v v' (fun n hn => by
    by_cases hs : sel n
    · rw [h1 n hs, h0 n hs, h n hn hs]
    exact hoff n hs) $$ Hp

theorem srvPrI_rbUpdS_key_meta (γr : ReadNames) (k0 : Nat) (γls : GName) (bk bk' : GMap GoString BktData) :
    ⊢ backend.rbUpdS (GF := GF) (srvPrI γr k0 γls) (fun n => n = go!"key" ∨ n = go!"meta") bk bk' := by
  apply srvPrI_rbUpdS
  rintro n hn (rfl | rfl)
  · exact False.elim ((by decide : go!"key" ∉ mvcc.restBuckets) hn)
  · exact False.elim ((by decide : go!"meta" ∉ mvcc.restBuckets) hn)

/-- I-L. Seed `srvPrI` from the restart image `srvImageM` (exact twin of `OpenSeed.srvPr_recv`, keeping
the stronger `restImgI` witness). -/
theorem srvPrI_recv (γr : ReadNames) (k0 : Nat) (d : mvcc.KBReal) (D : Data) (j : w64)
    (γls : GName) (hpre : γr.raft.pre = []) (hstart : γr.raft.ai0 = W64 0)
    (hc0 : γr.kv.c0 = W64 0) (hch : γr.kv.ch0 = apply.alarmChain true false false)
    (hlog0 : γr.kv.log0 = [[], []]) :
    srvImageM (GF := GF) γr.raft.raft j D ∗ srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗
      monoNatAuthOwn γls (1 : Qp).half (uint.nat j) ⊢ srvPrI γr k0 γls (rbData d.P D) := by
  iintro ⟨#Himg, #Hlog, #Hkv, Hls⟩
  ihave %hmt := kvInv_mt γr.raft γr.kv $$ Hkv
  iunfold srvImageM at Himg
  iunfold srvImageOn at Himg
  icases Himg with ⟨⟨%k, %hk, #Hdb⟩, -⟩
  iunfold dbImageOn at Hdb
  icases Hdb with ⟨%A, %u, #Hlb, %him, -⟩
  have er : γr.raft = ⟨γr.raft.raft, [], W64 0⟩ := by rw [← hpre, ← hstart]
  ihave #HA : srvRLogLb (GF := GF) γr.raft A $$ []
  · rw [er]; iexact Hlb
  ihave %hbk := restModelAt_bk_inv γr k0 A (by simp [hc0, hstart]) $$ [Hlog HA]
  · iframe Hlog HA
  obtain ⟨hlen, ⟨_, _, hr, ha⟩, _⟩ := him
  have he : uint.nat j = A.length := by
    simp only [show uint.Z (W64 0) = 0 from rfl, Int.zero_add] at hlen
    word
  iunfold srvPrI
  iexists A
  iframe HA
  isplitl [Hls]
  · rw [← he]; iexact Hls
  ipureintro
  obtain ⟨h0, h1, h2, h3⟩ := hk
  have hf : kvFold k A = kvFold γr.kv A := by
    unfold kvFold; rw [h0, h1, h2, hc0, hch, hlog0]
  constructor
  · obtain ⟨f, hft, hb⟩ := hr
    simp only [List.nil_append] at hft hb
    have ht : kvLeases k A = kvLeases γr.kv (γr.raft.pre ++ A) := by
      unfold kvLeases; rw [hpre, List.nil_append, hf]
    rw [ht, h3, ← hmt] at hft
    refine ⟨f, hft, fun n hn hna => ?_⟩
    rw [rbData_real_lookup d D n hn, hb n hn hna, ht, restLeasesWith_bk_congr _ _ _ _ hbk,
      hpre, List.nil_append, hc0, h0]
  · have hae : kvAuth k A = (srvImgModelOn γr A).2.2.2.2 := by
      unfold kvAuth
      rw [hf]
      unfold kvFold claimMask
      exact kvRaftOfOn_claimMaskFrom_fst _ _ _ _ _ _ rfl
    rw [hae] at ha
    exact authBucketsAt_rbData d D _ ha

/-- I-L. Restart I-L certificate (`ilCert` with `restImgI` only, excluding `bootWinOk`). -/
def ilCertI (γr : ReadNames) (k0 n0 : Nat) (v : GMap GoString BktData) (m : w64) : IProp GF :=
  iprop((∃ B : List EntryModel, srvRLogLb γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImgI γr k0 B v⌝) ∨
      (∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜A.length = n0 ∧ uint.nat m = n0 ∧ restImgI γr k0 A v⌝))

instance ilCertI_persistent (γr : ReadNames) (k0 n0 : Nat) (v : GMap GoString BktData) (m : w64) :
    Persistent (ilCertI (GF := GF) γr k0 n0 v m) := by
  unfold ilCertI; infer_instance

theorem ilCertI_to_ilCert (γr : ReadNames) (k0 n0 : Nat) (v : GMap GoString BktData) (m : w64) :
    ilCertI (GF := GF) γr k0 n0 v m ⊢ ilCert γr k0 n0 v m := by
  unfold ilCertI ilCert
  iintro (⟨%B, #HB, %he, %hI⟩ | ⟨%A, #HA, %h1, %h2, %hI⟩)
  · ileft; iexists B; iframe HB; ipureintro; exact ⟨he, Or.inl hI⟩
  · iright; iexists A; iframe HA; ipureintro; exact ⟨h1, h2, Or.inl hI⟩

/-- I-L. At stored index `0`, `ilCertI` on `rbData d.P S` yields `restImgI γr k0 [] S` on the observed
data `S` directly via `rbData_real_lookup`. -/
theorem ilCertI_zero_restImgI (γr : ReadNames) (k0 n0 : Nat) (d : mvcc.KBReal) (S : Data)
    (hz : γr.raft.ai0 = W64 0) (hm0 : uint.nat (metaIdx S) = 0) :
    ilCertI (GF := GF) γr k0 n0 (rbData d.P S) (metaIdx S) ⊢ ⌜restImgI γr k0 [] S⌝ := by
  have hrb : ∀ n ∈ mvcc.restBuckets, S.lookup n = (rbData d.P S).lookup n := fun n hn =>
    (rbData_real_lookup d S n hn).symm
  have hconv : restImgI γr k0 [] (rbData d.P S) → restImgI γr k0 [] S := by
    rintro ⟨⟨f, hf, hD⟩, ha⟩
    refine ⟨⟨f, hf, fun n hn hna => (hrb n hn).trans (hD n hn hna)⟩, ?_⟩
    have hdo : authDataOf S = authDataOf (rbData d.P S) := by
      unfold authDataOf
      rw [hrb go!"auth" (by decide), hrb go!"authUsers" (by decide), hrb go!"authRoles" (by decide)]
    unfold authBucketsAt at ha ⊢
    rw [hdo]; exact ha
  unfold ilCertI
  iintro (⟨%B, -, %he, %hI⟩ | ⟨%A, -, %h1, %h2, %hI⟩)
  · have hB : B = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [hz, show uint.Z (W64 0) = 0 from rfl] at he
      have : (uint.nat (metaIdx S) : Int) = uint.Z (metaIdx S) := by simp [uint.nat]
      omega
    subst hB; ipureintro; exact hconv hI
  · have hA : A = [] := by apply List.eq_nil_of_length_eq_zero; omega
    subst hA; ipureintro; exact hconv hI

/-- I-L. `il_commit` at `srvPrI` (using untouched `ilLk` and `restImgI_congr`). -/
theorem il_commitI (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (m : w64) (hpd : s.pending = false)
    (hok : commitOk s m) (v : GMap GoString BktData) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvPrI γr k0 γls v ∗ ilLk γr k0 γls s ⊢
      srvPrI γr k0 γls v ∗ ilLk γr k0 γls s ∗
        ∃ B : List EntryModel, srvRLogLb γr.raft B ∗ ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImgI γr k0 B v⌝ := by
  iintro ⟨#Hinv, Hpr, Hl⟩
  iunfold srvPrI at Hpr
  icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, %hlk, #Hrows, #Hrp⟩
  icases monoNatAuthOwn_agree γls _ _ _ _ $$ Hn HnA with %hag
  have hnA := hag.2
  subst hnA
  have hlk0 := hlk
  rw [ilBound_closed hpd] at hlk
  have hl : uint.Z s.eff ≤ uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.raft.ai0 + A.length ≤ uint.Z s.p := hlk.2
  unfold commitOk at hok
  iunfold ilReach at Hrp
  icases Hrp with ⟨%Bp, #HBp, %hBp⟩
  have e1 : (uint.nat m : Int) = uint.Z m := by simp [uint.nat]
  have e2 : (uint.nat γr.raft.ai0 : Int) = uint.Z γr.raft.ai0 := by simp [uint.nat]
  have hlen : ((Bp.take (uint.nat m - uint.nat γr.raft.ai0)).length : Int) = uint.Z m - uint.Z γr.raft.ai0 := by
    rw [List.length_take]; omega
  ihave #HB := srvRLogLb_mono γr.raft (Bp.take (uint.nat m - uint.nat γr.raft.ai0)) Bp (List.take_prefix _ _) $$ HBp
  ihave #Hrw := Hrows
  iunfold ilRows at Hrw
  ihave %hM := Hrw $$ %A %(Bp.take (uint.nat m - uint.nat γr.raft.ai0)) HA HB
  have hM' := hM hl (by omega)
  isplitl [HnA]
  · iunfold srvPrI; iexists A; iframe HA HnA; ipureintro; exact hrA
  isplitl [Hn]
  · iunfold ilLk; iexists A.length; iframe Hn Hrows
    isplitr; · ipureintro; exact hlk0
    iunfold ilReach; iexists Bp; iframe HBp; ipureintro; exact hBp
  iexists Bp.take (uint.nat m - uint.nat γr.raft.ai0)
  iframe HB
  ipureintro
  exact ⟨by omega, restImgI_congr hM' hrA⟩

/-- I-L. `lkCertW_writer` at `srvPrI` and `ilCertI`, leaving `writerLink` completely untouched. -/
theorem lkCertW_writerI (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertW γ (writerLink L γr k0 γl) (srvPrI γr k0 γ.ph.ls) (ilCertI γr k0 (uint.nat γ.ph.m0.1)) := by
  iintro #Hinv
  iunfold lkCertW
  iintro !> %v Hpr
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  iunfold consLk at HL
  icases HL with (⟨HB, Hls, %Hp⟩ | ⟨#Hbe, HL⟩)
  · iunfold lsOwn at Hls
    iunfold srvPrI at Hpr
    icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
    icases monoNatAuthOwn_agree γ.ph.ls _ _ _ _ $$ Hls HnA with %hag
    imodintro
    isplitl [HB Hls]
    · iunfold consLk; ileft; iframe HB; iunfold lsOwn; iframe Hls; ipureintro; exact Hp
    isplitl [HnA]
    · iunfold srvPrI; iexists A; iframe HA HnA; ipureintro; exact hrA
    have hm : m = γ.ph.m0.1 := by
      unfold commitOk at hok; rw [Hp] at hok; exact uint_Z_inj.mp (by omega)
    imodintro; iunfold ilCertI; iright; iexists A; iframe HA; ipureintro; exact ⟨hag.2.symm, by rw [hm], hrA⟩
  · iunfold writerLink at HL
    icases HL with ⟨HL0, Hrest⟩
    iunfold restLinkAt at Hrest
    icases Hrest with ⟨%e, %he, #Hmeta, Hl⟩
    have hm : commitOk { s with eff := e } m := ⟨Int.le_trans he hok.1, hok.2⟩
    icases il_commitI γr k0 γ.ph.ls { s with eff := e } m hpd hm v $$ [$Hinv $Hpr $Hl] with ⟨Hpr, Hl, #Hc⟩
    imodintro
    isplitl [HL0 Hl]
    · iunfold consLk; iright; iframe Hbe; simp only [writerLink]; iframe HL0
      iunfold restLinkAt; iexists e; iframe Hl Hmeta; ipureintro; exact he
    isplitl [Hpr]
    · iexact Hpr
    imodintro; iunfold ilCertI; ileft; iexact Hc

/-- I-L. Restart hook certificate at `ilCertI`: `ilCertI` on `rbData P S` at `metaIdxOf S`, or retired. -/
def openSeedHkI (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (γB : BNames)
    (S : Data) : IProp GF :=
  iprop(ilCertI γr k0 (uint.nat π0.m0.1) (rbData P S) (bkImage.metaIdxOf S) ∨
    applyRetired (γA.withPh (futPhys π0 γB)))

instance openSeedHkI_persistent (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : BParams) (γB : BNames) (S : Data) :
    Persistent (openSeedHkI (GF := GF) γr k0 γA π0 P γB S) := by
  unfold openSeedHkI; infer_instance

theorem openSeedHkI_to_openSeedHk (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : BParams) (γB : BNames) (S : Data) :
    openSeedHkI (GF := GF) γr k0 γA π0 P γB S ⊢ openSeedHk γr k0 γA π0 P γB S := by
  unfold openSeedHkI openSeedHk srvHk
  iintro (#Hc | #Hr)
  · ileft; iapply ilCertI_to_ilCert; iexact Hc
  · iright; iexact Hr

/-- I-L, I-B. `openSeed_hooksWriter_rt` at the stronger restart rest predicate `srvPrI` and `openSeedHkI`:
certifies `dsRt` AND `ilCertI` (giving `uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S`) with `Q` monotone
and `writerLink` untouched. -/
theorem openSeed_hooksWriter_rtI {gBoot : GName} (prv : Option Nat)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (ciSaved gBoot γr.raft.raft.cl γA) ∗ srvTermPos γr.raft.raft.cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) ∗ srvRaftLogInv γr.raft ⊢
      backend.hooksOk P (fun _ => W)
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB))
          (rtMeta γr.raft.raft.cl prv (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun _ => srvPrI γr k0 π0.ls) (openSeedHkI γr k0 γA π0 P) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hlog⟩
  iapply (hooksOk_server_rt (gBoot := gBoot) (Rw := TRow.triv) prv hOn hSave hPut hUR hID hName hSafe
    γr.raft.raft.cl γA π0 ci P (fun _ => W) bh lgh hP hH (fun _ => srvPrI γr k0 π0.ls)
    (fun _ => ilCertI γr k0 (uint.nat π0.m0.1)) (openSeedHkI γr k0 γA π0 P) (openSeedHkI γr k0 γA π0 P)
    (fun γB S m hm => by
      have he : bkImage.metaIdxOf S = m.1 := by rw [← metaIdx_of_metaIs hm]; rfl
      iintro %_ ⟨-, #H⟩ !>
      iunfold openSeedHkI
      icases H with (#Hc | #Hr)
      · ileft; rw [he]; iexact Hc
      · iright; iexact Hr)
    (fun γB st1 st' hs => by
      rcases hs with rfl | ⟨vb, rfl⟩
      · exact .rfl
      have hv : rbData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
          rbData P st1.S := rbData_put_other st1 _ _ _ false hH.2.2.2.2
      have hi : bkImage.metaIdxOf
          (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
          bkImage.metaIdxOf st1.S := by
        unfold bkImage.metaIdxOf; simp only [BSess.put]; rw [dget_put]
        have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
        simp [hk]
      unfold openSeedHkI; rw [hv, hi])
    (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  iintro !> %γB
  iapply lkCertW_writerI (γA.withPh (futPhys π0 γB)) (srvLink γr.raft.raft lw) γr k0 γl $$ Hlog

end defs
end Skel
end etcd_dist
end EtcdGrove
end Perennial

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

/-- Preserve provenance even if a save does not write either key. -/
def seedSaved (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys)
    (P : BParams) (B : BNames) (r : Option Nat) (S : Data) : IProp GF :=
  iprop(openSeedHk γr k0 γ π P B S ∗ dsRt γr.raft.raft.cl r S ∗
    ⌜uint.Z π.m0.1 ≤ uint.Z (metaIdx S)⌝)

instance seedSaved_persistent (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys)
    (P : BParams) (B : BNames) (r : Option Nat) (S : Data) :
    Persistent (seedSaved (GF := GF) γr k0 γ π P B r S) := by
  unfold seedSaved; infer_instance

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

end save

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
      unfold kvFold
      exact kvRaftOfOn_kvMask_fst _ _ _ _ _ rfl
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

end defs
end Skel
end etcd_dist
end EtcdGrove
end Perennial

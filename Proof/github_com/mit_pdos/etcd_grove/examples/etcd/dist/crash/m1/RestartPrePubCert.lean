/- Lean-first (no Rocq counterpart).
I-B, I-L, I-F. **Narrowed restart opener certificate (`openCertBRRt`) and restart-side pre-publication
timer producer (`RestartPrePubCert.lean`)** (#92 7704375339):
* `obsInX_rtMeta_frame`: frames arbitrary caller `Ir` and `Q (metaIdx S)` out of `obsInX` at `rtMeta`
  so the restart opener certificate fixes `Ir := True` and `Q := fun _ => True`.
* `obsInX_preNew_mvccImage`: pure entailment (`⊢`, zero mask, zero later credit) transferring
  `mvccImage D L c u` to `mvccImage S L c u` from `obsInX` and the pre-`mvcc.New` client halves
  `(ghostVar γB.view, ghostVar γB.dls ∅, ghostVar γB.fkd (fkVals D))` via `thinV` + `dlVd` +
  `mvccImage_congr`.
* `restartPreNewWitness` + `restartPreNewWitness_split` / `restartPreNewWitness_of_newPostKMIn`:
  packages the 4 pre-`mvcc.New` client halves (`view`, `dls`, `fkd`, `ck`) and proves exact
  extraction from `newPostKMIn ... D ∗ dghostVar π.ck (1/2) (claimOfP P D)` and restoration before
  `boot_storageRMP` / `mvcc.api.New`.
* `obsInX_prePub_metaIdx_eq` & `obsInX_preSwap_metaIdx_eq`: proves `metaIdx S = πs.m0.1` on the
  unpublished `consLk` left arm (post-`wp_ci_swapBoot_au`, returning `⌜metaIdx S = πs.m0.1⌝ ∨ bootEnded γ`)
  and before `wp_ci_swapBoot_au` (via `ghostVar π.mt`).
* `obsInX_preNew_hkSavedRows` & `obsInX_preNew_dbCertS`: complete restart-side producer for the entire
  pre-`mvcc.api.New` interval (including after the first `UnsafeSave` in `Finalize`, after `SetRaftTerm`,
  and during `NewLessor`), proving `hkSavedRows γr k0 S` and `dbCertS c.γ (openTag tag (uint.nat (metaIdx D))) S`.
* `restartCommitLaw_of_hkSavedRows`: lifts any commit-time producer of `srvRetired ρ ∨ hkSavedRows γr k0 S`
  at narrowed `(bootP, mvccW gx, rtMeta c.cl (openTag tag i0), Ir := True, Q := True)` directly into
  `cmtLastLawR` for `pendingKB`, `openSeedHkI`, and `savedLast`, discharging `applyRetired` via
  `writer_pending_hook`, `dsRt` via `obs_rtMeta`, `confRowW` via `srvHk_conf`, `srvImageOn` via
  `hkSavedRows_image`, and `kbStageB` advancement via `commit35_step` (fixing the `openTag` provenance
  mismatch in the earlier `liveStageR`-based `openCertBRRt`).
* `openCertBRRt`, `openCertBRRt_bootOpenLawRPTM`, `openCertBRRt_bootOpenLawRFPTM`: narrowed restart
  opener certificate pinned to real `(bootP, mvccW gx, Ir := True, Q := True, dbCertS c.γ tag D, ρ,
  pendingGuard, ilCertI, srvPrI)` and returning `bootOpenLawRPTM` / `bootOpenLawRFPTM`.

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvPrI
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DlLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.raft.v3 mvcc.api
open Perennial.EtcdGrove.Robust (atCtxD)

section prePubDefs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L, I-B. Frame arbitrary `Ir` and `Q (metaIdx S)` out of `obsInX` at `rtMeta`, reducing the
observer to `Ir := True` and `Q := fun _ => True`. -/
theorem obsInX_rtMeta_frame (cl : Cluster) (tag : Option Nat) (γ : ApplyNames) (π : ApplyPhys)
    (γB : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF)
    (S : Data) (X : VData) :
    obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P Ir Q)) S X ⊣⊢
      obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P iprop(True) (fun _ => iprop(True)))) S X ∗
        Ir ∗ Q (metaIdx S) := by
  constructor
  · iintro Ho
    iunfold obsInX at Ho
    icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
    iunfold batchLockInv at HPk
    icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
    iunfold rtMeta at HTM
    icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk, #Hds⟩, HIr, Hq, HQ⟩
    iunfold hkOwn at Hh Hh'
    ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
    have hi : metaIdx S = mm.1 := metaIdx_of_metaIs (metaIs_of_hkData hP heq.symm Hm)
    rw [hi]
    iframe HIr HQ
    iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      iunfold rtMeta
      isplitr [Hq]
      · iexists S'
        iunfold hkOwn
        iframe Hh' Hck Hrk Hds
        ipureintro; exact Hm
      · isplitr; · itrivial
        iframe Hq
    · iunfold hkOwn; iexact Hh
  · iintro ⟨Ho, HIr, HQ⟩
    iunfold obsInX at Ho
    icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
    iunfold batchLockInv at HPk
    icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
    iunfold rtMeta at HTM
    icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk, #Hds⟩, -, Hq, -⟩
    iunfold hkOwn at Hh Hh'
    ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
    have hi : metaIdx S = mm.1 := metaIdx_of_metaIs (metaIs_of_hkData hP heq.symm Hm)
    ihave HQ' : Q mm.1 $$ [HQ]
    · rw [← hi]; iexact HQ
    iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      iunfold rtMeta
      isplitr [HIr Hq HQ']
      · iexists S'
        iunfold hkOwn
        iframe Hh' Hck Hrk Hds
        ipureintro; exact Hm
      · iframe HIr Hq HQ'
    · iunfold hkOwn; iexact Hh

/-- I-B, I-L. **Pure pre-`mvcc.New` MVCC image transfer**: from `obsInX` at `S` and any positive
fractional shares of the pre-`mvcc.New` client halves `(γB.view @ sData P D, γB.dls @ ∅, γB.fkd @ fkVals D)`,
proves `□ mvccImage S L c u` directly from `mvccImage D L c u` with zero invariant access and zero
later credits, returning all linear resources intact. -/
theorem obsInX_preNew_mvccImage (γB : BNames) (P : BParams) (hbp : mvcc.bridgeParams P)
    (W Pk : IProp GF) (D S : Data) (X : VData) (L : mvcc.Log) (c : Int) (u : Bool)
    (qv qd qf : Qp) :
    obsInX γB P W Pk S X ∗
      ghostVar γB.view qv (sData P D) ∗
      ghostVar γB.dls qd (∅ : GMap (GoString × GoString) GoString) ∗
      ghostVar γB.fkd qf (fkVals D) ∗
      mvccImage D L c u ⊢
    obsInX γB P W Pk S X ∗
      ghostVar γB.view qv (sData P D) ∗
      ghostVar γB.dls qd (∅ : GMap (GoString × GoString) GoString) ∗
      ghostVar γB.fkd qf (fkVals D) ∗
      □ mvccImage S L c u := by
  have hHBk : P.HB go_etcd_io.etcd.server.v3.storage.schema.keyName = false := by
    rw [hbp.2.2.1]; simp
  have hSBk : P.SB go_etcd_io.etcd.server.v3.storage.schema.keyName = true := by
    rw [hbp.2.2.2.1]; simp
  iintro ⟨Ho, Hvw, Hdl, Hfk, #Him⟩
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hva, Hdls, Hhk, Hrb, Hfkd⟩
  iunfold viewAtD at Hva
  icases Hva with ⟨%Lv, Hvq, %hdl⟩
  iunfold viewQ at Hvq
  icases Hvq with ⟨Hvq, #Hthin⟩
  iunfold thinV at Hthin
  icases Hthin with ⟨%hthin, #HdlIs⟩
  ihave %heqL := ghostVar_agree γB.view _ _ _ _ $$ Hvq Hvw
  iunfold dlsOwn at Hdls
  ihave %heqX := ghostVar_agree γB.dls _ _ _ _ $$ Hdls Hdl
  iunfold fkdOwn at Hfkd
  ihave %heqF := ghostVar_agree γB.fkd _ _ _ _ $$ Hfkd Hfk
  have hkey : ∀ k : GoString,
      dget S go_etcd_io.etcd.server.v3.storage.schema.keyName k =
      dget D go_etcd_io.etcd.server.v3.storage.schema.keyName k := by
    intro k
    have hS := sData_lookupD P S (go_etcd_io.etcd.server.v3.storage.schema.keyName, k)
    have hD := sData_lookupD P D (go_etcd_io.etcd.server.v3.storage.schema.keyName, k)
    simp only [hHBk, Bool.false_eq_true, ↓reduceIte] at hS hD
    cases hs : dget S go_etcd_io.etcd.server.v3.storage.schema.keyName k with
    | some v =>
      have h1 : (sData P S).lookup (go_etcd_io.etcd.server.v3.storage.schema.keyName, k) = some v := by
        rw [hS, hs]
      have h2 := hthin _ _ h1
      rw [heqL, hD] at h2
      exact h2.symm
    | none =>
      cases hd : dget D go_etcd_io.etcd.server.v3.storage.schema.keyName k with
      | none => rfl
      | some v =>
        exfalso
        have h1 : Lv.lookup (go_etcd_io.etcd.server.v3.storage.schema.keyName, k) ≠ none := by
          rw [heqL, hD, hd]; simp
        have h2 : (sData P S).lookup (go_etcd_io.etcd.server.v3.storage.schema.keyName, k) = none := by
          rw [hS, hs]
        have h3 := hdl.1 (go_etcd_io.etcd.server.v3.storage.schema.keyName, k) hSBk hHBk h1 h2
        rw [heqX] at h3
        exact h3 (GMap.lookup_empty _)
  have hfkEq : fkVals S = fkVals D := heqF
  unfold fkVals at hfkEq
  have hfin : dget S go_etcd_io.etcd.server.v3.storage.schema.metaName go!"finishedCompactRev" =
      dget D go_etcd_io.etcd.server.v3.storage.schema.metaName go!"finishedCompactRev" :=
    congrArg Prod.fst hfkEq
  have hsch : dget S go_etcd_io.etcd.server.v3.storage.schema.metaName go!"scheduledCompactRev" =
      dget D go_etcd_io.etcd.server.v3.storage.schema.metaName go!"scheduledCompactRev" :=
    congrArg Prod.snd hfkEq
  iframe Hvw Hdl Hfk
  isplitl [HW HPk Hvq Hdls Hhk Hrb Hfkd]
  · iunfold obsInX
    iframe HW HPk Hhk Hrb
    isplitl [Hvq]
    · iunfold viewAtD
      iexists Lv
      isplitl [Hvq]
      · iunfold viewQ
        iframe Hvq
        iunfold thinV
        iframe HdlIs
        ipureintro; exact hthin
      · ipureintro; exact hdl
    · iunfold dlsOwn
      iunfold fkdOwn
      iframe Hdls Hfkd
  · iintro !>
    iapply (mvccImage_congr (D1 := D) (D2 := S) (fun k => (hkey k).symm) hfin.symm hsch.symm)
    iexact Him

/-- I-B, I-L. **Pre-`mvcc.api.New` client observation halves** at fraction `q` (`view`, `dls`, `fkd`, `ck`):
never mutated between `OpenBackendIn` / `RecoverSnapshotBackendPrIn` and `mvcc.api.New` (including across
`Finalize` / first `UnsafeSave`, `SetRaftTerm`, and `NewLessor`), and sufficient to produce
`hkSavedRows γr k0 S` and `dbCertS` on every pre-`New` commit. -/
def restartPreNewWitness (γB : BNames) (P : BParams) (π : ApplyPhys) (D : Data)
    (q : Qp := (1 : Qp).half) : IProp GF :=
  iprop(ghostVar γB.view q (sData P D) ∗
    ghostVar γB.dls q (∅ : GMap (GoString × GoString) GoString) ∗
    ghostVar γB.fkd q (fkVals D) ∗
    dghostVar π.ck (DFrac.own q) (claimOfP P D))

instance restartPreNewWitness_timeless (γB : BNames) (P : BParams) (π : ApplyPhys) (D : Data) (q : Qp) :
    Timeless (restartPreNewWitness (GF := GF) γB P π D q) := by
  unfold restartPreNewWitness; infer_instance

/-- Split and recombine fractional shares of `restartPreNewWitness`. -/
theorem restartPreNewWitness_split (γB : BNames) (P : BParams) (π : ApplyPhys) (D : Data) (a b : Qp) :
    restartPreNewWitness (GF := GF) γB P π D (a + b) ⊣⊢
      restartPreNewWitness γB P π D a ∗ restartPreNewWitness γB P π D b := by
  unfold restartPreNewWitness
  constructor
  · iintro ⟨Hv, Hd, Hf, Hc⟩
    icases ghostVar_split γB.view (sData P D) a b $$ Hv with ⟨Hv1, Hv2⟩
    icases ghostVar_split γB.dls (∅ : GMap (GoString × GoString) GoString) a b $$ Hd with ⟨Hd1, Hd2⟩
    icases ghostVar_split γB.fkd (fkVals D) a b $$ Hf with ⟨Hf1, Hf2⟩
    icases dghostVar_split π.ck (claimOfP P D) (DFrac.own a) (DFrac.own b) $$ [Hc] with ⟨Hc1, Hc2⟩
    · rw [DFrac.op_own]; iexact Hc
    iframe Hv1 Hd1 Hf1 Hc1 Hv2 Hd2 Hf2 Hc2
  · iintro ⟨⟨Hv1, Hd1, Hf1, Hc1⟩, ⟨Hv2, Hd2, Hf2, Hc2⟩⟩
    icombine Hv1 Hv2 as Hv
    icombine Hd1 Hd2 as Hd
    icombine Hf1 Hf2 as Hf
    icombine Hc1 Hc2 as Hc
    iframe Hv Hd Hf
    iExactEq Hc; rfl

/-- Extract `restartPreNewWitness` (`q = 1/2`) directly from `newPostKMIn`'s client halves and
`dghostVar π.ck (1/2) (claimOfP P D)`, and restore it back whole before `boot_storageRMP` / `mvcc.api.New`. -/
theorem restartPreNewWitness_of_newPostKMIn (γB : BNames) (P : BParams) (W Pk K : BNames → IProp GF)
    (b : Loc) (D : Data) (t : Option Fs.Ino) (Pr : BNames → GMap GoString BktData → IProp GF)
    (Hk : BNames → Data → IProp GF) (π : ApplyPhys) :
    newPostKMIn γB P W Pk K b D t Pr Hk ∗ dghostVar π.ck (DFrac.own (1 : Qp).half) (claimOfP P D) ⊣⊢
      restartPreNewWitness γB P π D (1 : Qp).half ∗
        (isBackendS γB P (W γB) (Pk γB) (Pk γB) iprop(True) b (Pr γB) (Hk γB) ∗
         isStopChansM γB P (W γB) (Pk γB) b t (Pr γB) ∗ K γB ∗
         ghostVar γB.cvw (1 : Qp).half () ∗ ghostVar γB.cln (1 : Qp).half true ∗
         plHook γB func.nil ∗ rbOwnIn γB (fun _ => True) (rbData P D) ∗
         ([∗list] _x ∈ List.replicate rdSlotsN (), rdTok γB P b) ∗
         dlInit γB ∗ monoNatAuthOwn γB.fk (1 : Qp).half (fkInit D) ∗
         fkVR γB ((fkWInit P D, hvWInit P D), fkInit D, fkVals D) ∗
         srSlot b ∗ rbClaimToks γB P (fun _ => True) ∗ okCl γB P D) := by
  constructor
  · iintro ⟨Hnew, Hck⟩
    iunfold newPostKMIn at Hnew
    icases Hnew with ⟨#HB, #HSC, HK, Hvw, Hpl, Hrb, Hrd, Hdl, Hfk, Hsr, Htok, Hok⟩
    iunfold bViewC at Hvw
    icases Hvw with ⟨Hv, Hcvw, Hcln⟩
    iunfold fkCl at Hfk
    icases Hfk with ⟨HfkA, Hfkd, Hdls, #HfkVR⟩
    iunfold fkdOwn at Hfkd
    iunfold dlsOwn at Hdls
    isplitl [Hv Hdls Hfkd Hck]
    · iunfold restartPreNewWitness
      iframe Hdls Hfkd Hck
      iExactEq Hv; rfl
    · iframe HB HSC HK Hcvw Hcln Hpl Hrb Hrd Hdl HfkA HfkVR Hsr Htok Hok
  · iintro ⟨Hwit, #HB, #HSC, HK, Hcvw, Hcln, Hpl, Hrb, Hrd, Hdl, HfkA, #HfkVR, Hsr, Htok, Hok⟩
    iunfold restartPreNewWitness at Hwit
    icases Hwit with ⟨Hv, Hdls, Hfkd, Hck⟩
    iframe Hck
    iunfold newPostKMIn
    iframe HB HSC HK Hpl Hrb Hrd Hdl Hsr Htok Hok
    isplitl [Hv Hcvw Hcln]
    · iunfold bViewC
      iframe Hcvw Hcln
      iExactEq Hv; rfl
    · iunfold fkCl
      iunfold fkdOwn
      iunfold dlsOwn
      iframe HfkA Hfkd Hdls HfkVR

/-- I-L, I-B. **Pre-swap index pin** (between `OpenBackendIn` and `wp_ci_swapBoot_au`): `ghostVar π.mt q π.m0.1`
agrees directly with `batchLockInv`'s mirror half, proving `metaIdx S = π.m0.1`. -/
theorem obsInX_preSwap_metaIdx_eq (cl : Cluster) (tag : Option Nat) (γ : ApplyNames) (π : ApplyPhys)
    (γB : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF)
    (S : Data) (X : VData) (q : Qp) :
    ghostVar π.mt q π.m0.1 ∗
      obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P Ir Q)) S X ⊢
    ghostVar π.mt q π.m0.1 ∗
      obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P Ir Q)) S X ∗
      ⌜metaIdx S = π.m0.1⌝ := by
  iintro ⟨Hmt0, Ho⟩
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hml, HTM, Htk, Hreg, Hterm⟩
  iunfold rtMeta at HTM
  icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk, #Hds⟩, HIr⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hiS : metaIdx S = mm.1 := metaIdx_of_metaIs (metaIs_of_hkData hP heq.symm Hm)
  ihave %hmm := ghostVar_agree π.mt _ _ _ _ $$ Hml Hmt0
  iframe Hmt0
  isplitl [HW Hml Htk Hreg Hterm HIr Hh' Hck Hh Hv Hd Hr Hf]
  · iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hml Htk Hreg Hterm
      iunfold rtMeta
      iframe HIr
      iexists S'
      iunfold hkOwn
      iframe Hh' Hck Hrk Hds
      ipureintro; exact Hm
    · iunfold hkOwn; iexact Hh
  · ipureintro; rw [hiS]; exact hmm

/-- I-L, I-B. **Post-swap, pre-publication index pin**: opens `consInv` with the active selection share
`ghostVar γ.cur q π` and `obsInX` at `rtMeta`. On the unpublished boot arm of `consLk`,
proves `metaIdx S = π.m0.1`; on the published arm, returns persistent `bootEnded γ`. All linear
resources are returned intact. -/
theorem obsInX_prePub_metaIdx_eq (cl : Cluster) (tag : Option Nat) (γ : ApplyNames) (π : ApplyPhys)
    (γB : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF)
    (Q : w64 → IProp GF) (Lk : TLink GF) (S : Data) (X : VData) (q : Qp) (E : CoPset)
    (hE : ↑applyN ⊆ E) :
    inv applyN (consInv γ TRow.triv Lk) ∗
      ghostVar γ.cur q π ∗
      obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P Ir Q)) S X ⊢
    |={E}=>
      ghostVar γ.cur q π ∗
      obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P Ir Q)) S X ∗
      (⌜metaIdx S = π.m0.1⌝ ∨ bootEnded γ) := by
  iintro ⟨#Hinv, Hcu, Ho⟩
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hml, HTM, Htk, Hreg, Hterm⟩
  iunfold rtMeta at HTM
  icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk, #Hds⟩, HIr⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hiS : metaIdx S = mm.1 := metaIdx_of_metaIs (metaIs_of_hkData hP heq.symm Hm)
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π', %l, %s, %mi, %w, Hcur, Hstate, Hrest, #HRw, Hlk⟩
  icombine Hcu Hcur gives %Hπ
  obtain ⟨-, hπeq⟩ := Hπ
  subst π'
  iunfold consLk at Hlk
  icases Hlk with (⟨HLB, Hls, %Hsp⟩ | ⟨#Hbe, HLk⟩)
  · icases Hstate with (Hat | Hfr)
    · iunfold consInvAt at Hat
      icases Hat with ⟨Hci, Hst, Hmt, Hwr, %Hmk, %Hk0, %Hge, Hfl, Hfz, Hhkc, %Hw⟩
      ihave %hmi := ghostVar_agree π.mt _ _ _ _ $$ Hml Hmt
      cases hpd : s.pending
      · isimp only [flightInv, hpd] at Hfl
        icases Hfl with %Hstok
        have hle1 : uint.Z mi ≤ uint.Z (ciEff (γ.withPh π) s.k) :=
          consInvAt_mi (γ.withPh π) s mi Hmk Hk0
        have hle2 : uint.Z (ciEff (γ.withPh π) s.k) ≤ uint.Z s.p := Hstok.2
        have hge' : uint.Z π.m0.1 ≤ uint.Z mi := Hge
        have hsp' : s.p = π.m0.1 := Hsp
        have hmm : mm.1 = π.m0.1 := by
          rw [hmi]; exact uint_Z_inj.mp (by rw [hsp'] at hle2; omega)
        imod Hclose $$ [Hcur Hci Hst Hmt Hwr Hfz Hhkc Hrest HLB Hls] with -
        · inext; iunfold consInv
          iexists π, l, s, mi, w
          iframe Hcur Hrest HRw
          isplitl [Hci Hst Hmt Hwr Hfz Hhkc]
          · ileft; iunfold consInvAt; iframe Hci Hst Hmt Hwr Hfz Hhkc
            isplitr; · ipureintro; exact Hmk
            isplitr; · ipureintro; exact Hk0
            isplitr; · ipureintro; exact Hge
            isplitr; · unfold flightInv; rw [hpd]; ipureintro; exact Hstok
            ipureintro; exact Hw
          · iunfold consLk; ileft; iframe HLB Hls; ipureintro; exact Hsp
        imodintro
        iframe Hcu
        isplitl [HW Hml Htk Hreg Hterm HIr Hh' Hck Hh Hv Hd Hr Hf]
        · iunfold obsInX
          iframe HW Hv Hd Hr Hf
          isplitr [Hh]
          · iunfold batchLockInv; iexists mm; iframe Hml Htk Hreg Hterm
            iunfold rtMeta; iframe HIr; iexists S'; iunfold hkOwn; iframe Hh' Hck Hrk Hds
            ipureintro; exact Hm
          · iunfold hkOwn; iexact Hh
        · ileft; ipureintro; rw [hiS]; exact hmm
      · isimp only [flightInv, hpd] at Hfl
        icases Hfl with ⟨Htk', -⟩
        iexfalso
        iapply token_exclusive $$ Htk Htk'
    · iunfold consFrozen at Hfr
      icases Hfr with ⟨Hci, Hst, Hst4, Hmt, Hwr, ⟨%Hmi, %Hge, %Hw0, %Hpd, %Hstok⟩, Hhkc, %Hw⟩
      ihave %hmi := ghostVar_agree π.mt _ _ _ _ $$ Hml Hmt
      have hle2 : uint.Z (ciEff (γ.withPh π) s.k) ≤ uint.Z s.p := Hstok.2
      have hge' : uint.Z π.m0.1 ≤ uint.Z mi := Hge
      have hsp' : s.p = π.m0.1 := Hsp
      have hmm : mm.1 = π.m0.1 := by
        rw [hmi]; exact uint_Z_inj.mp (by rw [← Hmi, hsp'] at hle2; omega)
      imod Hclose $$ [Hcur Hci Hst Hst4 Hmt Hwr Hhkc Hrest HLB Hls] with -
      · inext; iunfold consInv
        iexists π, l, s, mi, w
        iframe Hcur Hrest HRw
        isplitl [Hci Hst Hst4 Hmt Hwr Hhkc]
        · iright; iunfold consFrozen; iframe Hci Hst Hst4 Hmt Hwr Hhkc
          isplitr; · ipureintro; exact ⟨Hmi, Hge, Hw0, Hpd, Hstok⟩
          ipureintro; exact Hw
        · iunfold consLk; ileft; iframe HLB Hls; ipureintro; exact Hsp
      imodintro
      iframe Hcu
      isplitl [HW Hml Htk Hreg Hterm HIr Hh' Hck Hh Hv Hd Hr Hf]
      · iunfold obsInX
        iframe HW Hv Hd Hr Hf
        isplitr [Hh]
        · iunfold batchLockInv; iexists mm; iframe Hml Htk Hreg Hterm
          iunfold rtMeta; iframe HIr; iexists S'; iunfold hkOwn; iframe Hh' Hck Hrk Hds
          ipureintro; exact Hm
        · iunfold hkOwn; iexact Hh
      · ileft; ipureintro; rw [hiS]; exact hmm
  · imod Hclose $$ [Hcur Hstate Hrest HLk] with -
    · inext; iunfold consInv
      iexists π, l, s, mi, w
      iframe Hcur Hstate Hrest HRw
      iunfold consLk; iright; iframe Hbe HLk
    imodintro
    iframe Hcu
    isplitl [HW Hml Htk Hreg Hterm HIr Hh' Hck Hh Hv Hd Hr Hf]
    · iunfold obsInX
      iframe HW Hv Hd Hr Hf
      isplitr [Hh]
      · iunfold batchLockInv; iexists mm; iframe Hml Htk Hreg Hterm
        iunfold rtMeta; iframe HIr; iexists S'; iunfold hkOwn; iframe Hh' Hck Hrk Hds
        ipureintro; exact Hm
      · iunfold hkOwn; iexact Hh
    · iright; iExactEq Hbe; rfl

/-- I-B, I-L. **Restart-side pre-`mvcc.api.New` producer of `hkSavedRows γr k0 S`**:
on any commit before `mvcc.api.New` (after `OpenBackendIn`, after `Finalize` / first `UnsafeSave`,
after `SetRaftTerm`, or during `NewLessor`), `obsInX` at `rtMeta` + `dbCertS c.γ tag D` + `ilCertI` +
`restartPreNewWitness bk.γB bk.P π D q` + `metaIdx S = metaIdx D` directly produce `hkSavedRows γr k0 S`
with ZERO invariant opens and ZERO later credits, returning `obsInX` and `restartPreNewWitness` intact. -/
theorem obsInX_preNew_hkSavedRows
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (D S : Data) (X : VData) (q : Qp) (hmi : metaIdx S = metaIdx D) :
    let Pk := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
    dbCertS (GF := GF) c.γ tag D ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ∗
      restartPreNewWitness bk.γB bk.P π D q ⊢
    obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ∗
      restartPreNewWitness bk.γB bk.P π D q ∗
      hkSavedRows γr k0 S := by
  intro Pk
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  iintro ⟨#HcertD, #Hil, Ho, Hwit⟩
  iunfold dbCertS at HcertD
  icases HcertD with ⟨#HimgD, -, -⟩
  icases srvImageOn_at (GF := GF) c.γ γr.kv hpin (metaIdx D) D $$ HimgD with ⟨%A0, %u0, #HA0, %hD, #HmvD, -⟩
  obtain ⟨hDlen, -, hDst, hDclm⟩ := hD
  have hA0len : uint.nat (metaIdx S) = A0.length := by
    rw [hmi]; have := uint_nat_eq (metaIdx D); omega
  have hDclmP : claimOfP bk.P D = kvClaim γr.kv A0 := by
    rw [claimOfP_hk hclaim D]
    exact hDclm
  iunfold restartPreNewWitness at Hwit
  icases Hwit with ⟨Hvw, Hdl, Hfk, Hck⟩
  icases obsInX_preNew_mvccImage bk.γB bk.P hbp (mvccW bk.gx) Pk D S X
      (kvModel γr.kv A0) (crevOf γr.kv A0) u0 q q q $$ [Ho Hvw Hdl Hfk] with ⟨Ho, Hvw, Hdl, Hfk, #HmvS⟩
  · iframe Ho Hvw Hdl Hfk HmvD
  have hrt := obs_rtMeta (GF := GF) c.cl tag' (γA.withPh π) π bk.γB bk.P hP (mvccW bk.gx) iprop(True) (fun _ => iprop(True)) S X
  icases hrt.1 $$ Ho with ⟨Ho, #Hds⟩
  icases obsInX_metaClaim c.cl γA π bk hP iprop(True) (fun _ => iprop(True)) S X (kvClaim γr.kv A0) q
      $$ [Ho Hck] with ⟨Ho, Hck, ⟨%hmetaS, %hclmS⟩⟩
  · iframe Ho; rw [← hDclmP]; iexact Hck
  icases obsInX_ciPair c.cl γA π bk.γB bk.P hP (mvccW bk.gx) iprop(True) (fun _ => iprop(True)) S X
      $$ Ho with ⟨Ho, #Hpair⟩
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pk S X $$ [Ho]
  · iapply hrt.2; iframe Ho Hds
  ihave %hzero : ⌜A0 = [] → restImgI γr k0 A0 S⌝ $$ []
  · by_cases hA0nil : A0 = []
    · have hmS0 : uint.nat (metaIdx S) = 0 := by rw [hA0len, hA0nil]; rfl
      ihave %hr0 := ilCertI_zero_restImgI γr k0 (uint.nat (metaIdx D)) bk S hz hmS0 $$ Hil
      ipureintro; intro _; subst hA0nil; exact hr0
    · ipureintro; intro h; exact absurd h hA0nil
  iframe Ho
  isplitl [Hvw Hdl Hfk Hck]
  · iunfold restartPreNewWitness; iframe Hvw Hdl Hfk; rw [hDclmP]; iexact Hck
  · iunfold hkSavedRows
    isplitr
    · iexists A0, u0
      isplitr
      · rw [hc]; iexact HA0
      isplitr
      · ipureintro; exact ⟨hA0len, hzero, hmetaS, hDst, hclmS⟩
      · iexact HmvS
    · rw [hcl]
      icases Hpair with (%hzS | #HpS)
      · ileft; ipureintro; exact hzS
      · iright; iexact HpS

/-- I-B, I-L. **Restart-side pre-`mvcc.api.New` producer of `dbCertS c.γ (openTag tag (uint.nat (metaIdx D))) S`**:
combines `obsInX_preNew_hkSavedRows` with `obs_rtMeta`, `srvHk_conf`, and `hkSavedRows_image` at the
commit mask `(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN`. -/
theorem obsInX_preNew_dbCertS
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (D S : Data) (X : VData) (q : Qp) (hmi : metaIdx S = metaIdx D) :
    let tag' := openTag tag (uint.nat (metaIdx D))
    let Pk := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
    srvRaftLogInv (GF := GF) γr.raft ∗
      dbCertS (GF := GF) c.γ tag D ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ∗
      restartPreNewWitness bk.γB bk.P π D q ⊢
    |={(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN}=>
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ∗
      restartPreNewWitness bk.γB bk.P π D q ∗
      dbCertS (GF := GF) c.γ tag' S := by
  intro tag' Pk
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  iintro ⟨#HL, #HcertD, #Hil, Ho, Hwit⟩
  icases obsInX_preNew_hkSavedRows c γr k0 tag tag' γA π bk hP hbp hclaim hc hpin D S X q hmi
      $$ [Ho Hwit] with ⟨Ho, Hwit, Hrows⟩
  · iframe HcertD Hil Ho Hwit
  have hrt := obs_rtMeta (GF := GF) c.cl tag' (γA.withPh π) π bk.γB bk.P hP (mvccW bk.gx) iprop(True) (fun _ => iprop(True)) S X
  icases hrt.1 $$ Ho with ⟨Ho, #Hds⟩
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pk S X $$ [Ho]
  · iapply hrt.2; iframe Ho Hds
  ihave #Hhk : srvHk γr k0 (uint.nat (metaIdx D)) bk.P S $$ []
  · iunfold srvHk; iapply ilCertI_to_ilCert; iExactEq Hil; rfl
  ihave #Himg := hkSavedRows_image (GF := GF) c.γ γr k0 (uint.nat (metaIdx D)) bk.P S hp hc hpin $$ [$HL $Hhk $Hrows]
  imod srvHk_conf γr k0 (uint.nat (metaIdx D)) bk.P S hp hpin.1 bk.γB path hns $$ [$HL $Hhk] with Hconf
  imodintro
  iframe Ho Hwit
  iunfold dbCertS
  iframe Himg Hds
  have hcl' : γr.raft.raft.cl = c.γ.cl := by rw [hc]
  rw [← hcl']; iexact Hconf

/-- I-B, I-L, I-F. **Lifting any narrowed `srvRetired ρ ∨ hkSavedRows γr k0 S` observer to the full
`pendingKB` commit law** at `rtMeta c.cl (openTag tag (uint.nat (metaIdx D)))`, `openSeedHkI`, and
`savedLast`: frames caller `Ir`/`Q`, resolves `applyRetired` via `writer_pending_hook`, extracts `dsRt`
via `obs_rtMeta`, derives `confRowW` via `srvHk_conf`, builds `srvImageOn` via `hkSavedRows_image`,
advances `kbStageB` via `commit35_step` (handling `openTag` provenance cleanly!), and short-circuits
`srvRetired ρ`. -/
theorem restartCommitLaw_of_hkSavedRows
    (c : DataNU) (γc γb ρ : GName) (tag : Option Nat)
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Lk : TLink GF) (q : Qp)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (D : Data) (hm : metaIs D π0.m0) :
    let π := futPhys π0 bk.γB
    let tag' := openTag tag (uint.nat (metaIdx D))
    let Pk0 := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
    let Pk := batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P Ir Q)
    srvRaftLogInv γr.raft ∗ bootClosed γb ∗
      inv applyN (consInv γA TRow.triv Lk) ∗
      (□ ∀ (S : Data) (X : VData),
        ⌜uint.nat (metaIdx D) ≤ uint.nat (metaIdx S)⌝ -∗
        ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) -∗
        pendingGuard γA π q -∗
        obsInX bk.γB bk.P (mvccW bk.gx) Pk0 S X -∗
        srvPrI γr k0 π0.ls (rbData bk.P S) -∗
        |={(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN}=>
        pendingGuard γA π q ∗
        obsInX bk.γB bk.P (mvccW bk.gx) Pk0 S X ∗
        srvPrI γr k0 π0.ls (rbData bk.P S) ∗
        (srvRetired ρ ∨ hkSavedRows γr k0 S)) ⊢
    cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk (srvPrI γr k0 π0.ls)
      (pendingKB c γc γb ρ tag γA π q)
      (openSeedHkI γr k0 γA π0 bk.P bk.γB)
      (savedLast π0.q (uint.nat (metaIdx D))) := by
  intro π tag' Pk0 Pk
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hmiD : uint.nat π0.m0.1 = uint.nat (metaIdx D) := by rw [metaIdx_of_metaIs hm]
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hcm : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hcm p ⟨h, e⟩⟩
  unfold cmtLastLawR
  iintro ⟨#HL, #Hcl, #Hinv, #HobsLaw⟩ !> %Dl %Dn %S %X HK Hlast Ho Hpr #Hhook
  iunfold savedLast at Hlast
  icases Hlast with ⟨Hlast, %hb⟩
  have hrt := obs_rtMeta c.cl tag' (γA.withPh π) π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X
  icases hrt.1 $$ Ho with ⟨HoM, #Hds⟩
  icases obsInX_floorLast c.cl γA π bk.γB bk.P hP (mvccW bk.gx) Ir Q Dn S X $$ [HoM Hlast]
    with ⟨⟨%hle, #Hnew⟩, HoM, -⟩
  · iframe HoM Hlast
  have hs : uint.nat (metaIdx D) ≤ uint.nat (metaIdx S) := Nat.le_trans hb hle
  ihave Hnext : savedLast π0.q (uint.nat (metaIdx D)) S $$ []
  · iunfold savedLast; iframe Hnew; ipureintro; exact hs
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pk S X $$ [HoM]
  · iapply hrt.2; iframe HoM Hds
  iunfold pendingKB at HK
  icases HK with (#Hret | ⟨HG, HK⟩)
  · imodintro
    iframe Hnext Ho Hpr
    iunfold pendingKB; ileft; iexact Hret
  have hfr := obsInX_rtMeta_frame c.cl tag' γA π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X
  icases hfr.1 $$ Ho with ⟨Ho0, HIr, HQ⟩
  iunfold obsInX at Ho0
  icases Ho0 with ⟨Hw, Hb, Hrest⟩
  iunfold pendingGuard at HG
  iunfold openSeedHkI at Hhook
  ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh π) TRow.triv Lk) $$ []
  · iExactEq Hinv; rfl
  imod writer_pending_hook (γA.withPh π) TRow.triv Lk
      (rtMeta c.cl tag' π bk.γB bk.P iprop(True) (fun _ => iprop(True)))
      (ilCertI γr k0 (uint.nat π0.m0.1) (rbData bk.P S) (bkImage.metaIdxOf S))
      _ hF q $$ Hinv' HG Hb Hhook with ⟨HG, Hb, #Hil⟩
  ihave #Hil' : ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) $$ []
  · rw [← hmiD]; iExactEq Hil; rfl
  ihave Ho0 : obsInX bk.γB bk.P (mvccW bk.gx) Pk0 S X $$ [Hw Hb Hrest]
  · iunfold obsInX; iframe Hw Hb Hrest
  ihave HG' : pendingGuard γA π q $$ [HG]
  · iunfold pendingGuard; iexact HG
  imod HobsLaw $$ %S %X %hs Hil' HG' Ho0 Hpr with ⟨HG, Ho0, Hpr, Hres⟩
  icases Hres with (#Hret | Hrows)
  · imodintro
    iframe Hnext Hpr
    isplitr [Ho0 HIr HQ]
    · iunfold pendingKB; ileft; iexact Hret
    · iapply hfr.2; iframe Ho0 HIr HQ
  · ihave #Hhk : srvHk γr k0 (uint.nat (metaIdx D)) bk.P S $$ []
    · iunfold srvHk; iapply ilCertI_to_ilCert; iExactEq Hil'; rfl
    ihave #Himg := hkSavedRows_image (GF := GF) c.γ γr k0 (uint.nat (metaIdx D)) bk.P S hp hc hpin $$ [$HL $Hhk $Hrows]
    imod srvHk_conf γr k0 (uint.nat (metaIdx D)) bk.P S hp hpin.1 bk.γB path hns $$ [$HL $Hhk] with Hconf
    ihave #Hcert : dbCertS c.γ tag' S $$ [Hconf]
    · iunfold dbCertS
      iframe Himg Hds
      have hcl' : γr.raft.raft.cl = c.γ.cl := by rw [hc]
      rw [← hcl']; iexact Hconf
    imod commit35_step c γc γb tag (uint.nat (metaIdx D)) Dl Dn S hb hle $$ Hcl HK Hcert with HK
    imodintro
    iframe Hnext Hpr
    isplitl [HG HK]
    · iunfold pendingKB; iright; iframe HG HK
    · iapply hfr.2; iframe Ho0 HIr HQ

/-- I-L. Freeze-certificate producer property at `ilCertI` (stronger restart rest-bucket invariant). -/
def srvHkRowPropI (P : BParams) (γr : ReadNames) (k0 : Nat) (m0 : w64)
    (Hk : Data → IProp GF) : Prop :=
  (⊢ iprop(□ (∀ (S : Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
      □ ilCertI γr k0 (uint.nat m0) (rbData P S) mm.1 -∗ □ Hk S))) ∧
  (⊢ iprop(□ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S)))

theorem srvHkRowPropI_openSeedI
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (hH : storage.hooksParams P) (m0 : w64) (hm0 : m0 = π0.m0.1) (γB : BNames) :
    srvHkRowPropI (GF := GF) P γr k0 m0 (openSeedHkI γr k0 γA π0 P γB) := by
  subst hm0
  refine ⟨?_, ?_⟩
  · iintro !> %S %mm %hm #Hc !>
    have he : bkImage.metaIdxOf S = mm.1 := by rw [← metaIdx_of_metaIs hm]; rfl
    iunfold openSeedHkI; ileft; rw [he]; iexact Hc
  · iintro !> %st1 %st' %hs #H !>
    rcases hs with rfl | ⟨vb, rfl⟩
    · iexact H
    have hv : rbData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        rbData P st1.S := rbData_put_other st1 _ _ _ false hH.2.2.2.2
    have hi : bkImage.metaIdxOf
        (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        bkImage.metaIdxOf st1.S := by
      unfold bkImage.metaIdxOf; simp only [BSess.put]; rw [dget_put]
      have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
      simp [hk]
    iunfold openSeedHkI at H; iunfold openSeedHkI; rw [hv, hi]; iexact H

/-- I-L. Zero-index rest row from `ilCertI`: `uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S`. -/
theorem openSeedHkI_zero_restImgI
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (d : mvcc.KBReal)
    (γB : BNames) (S : Data) (hz : γr.raft.ai0 = W64 0) (h0 : uint.nat (metaIdx S) = 0) :
    ilCertI (GF := GF) γr k0 (uint.nat π0.m0.1) (rbData d.P S) (bkImage.metaIdxOf S) ⊢
      ⌜restImgI γr k0 [] S⌝ :=
  ilCertI_zero_restImgI γr k0 (uint.nat π0.m0.1) d S hz h0

end prePubDefs

section narrowedOpenCert
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-F. **Narrowed saved-CI restart opener certificate (`openCertBRRt`)** (#92 7704375339):
pinned to the real opening inputs:
* `P := bootP (storage.openLimit cfg)` (no arbitrary `P`)
* `W := mvcc.api.mvccW gx` for the real open's `gx : GName` (no arbitrary `W`)
* `Ir := True`, `Q := fun _ => True` (no arbitrary `Ir` or `Q`; caller `Ir`/`Q` are framed outside via
  `obsInX_rtMeta_frame`)
* initial image `D` carrying `dbCertS c.γ tag D` (not unconstrained `D`)
* concrete generation retirement name `ρ`, real `pendingGuard γA (futPhys π0 γB) (1/4)`, resolved
  `ilCertI` (past `applyRetired` via `writer_pending_hook`), `srvPrI`, and `uint.nat (metaIdx D) ≤ uint.nat (metaIdx S)`
* target narrowed to `srvRetired ρ ∨ hkSavedRows γr k0 S` (matching both `obsInX_preNew_hkSavedRows`
  before `mvcc.api.New` and `SnapshotRow.readLocked` + `SrvClaimSaved` after publication; `dsRt`, `confRowW`,
  `srvImageOn`, and `openTag` provenance advancement via `commit35_step` are all discharged in
  `openCertBRRt_bootOpenLawRPTM`). -/
def openCertBRRt (c : DataNU) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (gBoot : GName) (tag : Option Nat) (γb ρ : GName)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (gx : GName) (γA : ApplyNames) (π0 : ApplyPhys)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (lw γl : GName) (D : backend.Data),
    bootClosed γb -∗
    dbCertS c.γ tag D -∗
    ⌜0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57 ∧
      metaIs D π0.m0 ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧
      γr.kv.c0 = W64 0 ∧ γr.kv.ch0 = apply.alarmChain true false false ∧
      γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (ciSaved gBoot c.cl γA) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    kvInv (GF := GF) γr.raft γr.kv ={⊤}=∗
    □ (∀ (γB : BNames) (path : GoString),
      ⌜γB.db.ns = dbNs path⌝ -∗
      □ ∀ (S : Data) (X : VData),
        ⌜uint.nat (metaIdx D) ≤ uint.nat (metaIdx S)⌝ -∗
        ilCertI γr k0 (uint.nat (metaIdx D)) (rbData (bootP (storage.openLimit cfg)) S) (metaIdx S) -∗
        pendingGuard γA (futPhys π0 γB) (1 : Qp).half.half -∗
        obsInX γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv (γA.withPh (futPhys π0 γB))
            (rtMeta c.cl (openTag tag (uint.nat (metaIdx D))) (futPhys π0 γB) γB
              (bootP (storage.openLimit cfg)) iprop(True) (fun _ => iprop(True)))) S X -∗
        srvPrI γr k0 π0.ls (rbData (bootP (storage.openLimit cfg)) S) -∗
        |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=>
        pendingGuard γA (futPhys π0 γB) (1 : Qp).half.half ∗
        obsInX γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv (γA.withPh (futPhys π0 γB))
            (rtMeta c.cl (openTag tag (uint.nat (metaIdx D))) (futPhys π0 γB) γB
              (bootP (storage.openLimit cfg)) iprop(True) (fun _ => iprop(True)))) S X ∗
        srvPrI γr k0 π0.ls (rbData (bootP (storage.openLimit cfg)) S) ∗
        (srvRetired ρ ∨ hkSavedRows γr k0 S)))

instance openCertBRRt_persistent (c : DataNU) (L : GooseLocalGS GF) :
    Persistent (openCertBRRt (G := G) c L) := by
  unfold openCertBRRt; infer_instance

/-- I-B, I-L, I-F. **Narrowed `openCertBRRt` gives `bootOpenLawRPTM` for `pendingMd`** at `ciSaved gBoot`,
`rtMeta c.cl (openTag r (uint.nat (metaIdx D)))`, `srvPrI`, and `openSeedHkI`, with `savedLast` and
`commit35_step` discharging `openTag` provenance on both kept and recovery arms. -/
theorem openCertBRRt_bootOpenLawRPTM
    (c : DataNU) (L : GooseLocalGS GF) (γc γb ρ : GName) (r : Option Nat)
    (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hQ : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBRRt c L -∗ bootClosed γb -∗
      dbCertS c.γ r D -∗
      srvRaftLogInv (GF := GF) γr.raft -∗ kvInv (GF := GF) γr.raft γr.kv -∗
      bootOpenLawRPTM c.cl (fun gBoot γA => ciSaved gBoot c.cl γA)
        (rtMeta c.cl (openTag r (uint.nat (metaIdx D))))
        (bootP (storage.openLimit cfg))
        (fun γA π0 => pendingMd c γc γb ρ r γA π0 (1 : Qp).half.half gic gout γt) D
        (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q
        (fun γ => srvPrI γr k0 γ.ph.ls)
        (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D) (Hk γB)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hraft, hpre, hai0, hc0, hch0, hlog0, hmt⟩ := hfacts
  have hcl : γr.raft.raft.cl = c.cl := by rw [hraft]
  have hc : γr.raft = ⟨c.γ, [], W64 0⟩ := by
    cases h : γr.raft; simp only [h] at hraft hpre hai0; subst hraft hpre hai0; rfl
  have hpin : kvPin c.γ γr.kv := ⟨hc0, hch0, hlog0, hmt⟩
  let kb0 : mvcc.KBReal := bootKB Classical.ofNonempty null 0 (storage.openLimit cfg)
  have hkbP0 : kb0.P = bootP (storage.openLimit cfg) := bootKB_P_eq _ _ _ _
  have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
  obtain ⟨_, hP, hH, hWf, hlimEq, _⟩ := hp0
  rw [hkbP0] at hP hH hWf hlimEq
  iintro #Hcert #Hcl #HcertD #Hlog #Hkv
  ihave #Himg : srvImageM (GF := GF) γr.raft.raft (metaIdx D) D $$ []
  · iunfold dbCertS at HcertD
    icases HcertD with ⟨#Hi0, -, -⟩
    rw [hraft]; iunfold srvImageM; iexact Hi0
  iunfold bootOpenLawRPTM
  iintro !> %gBoot %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv
  iunfold openCertBRRt at Hcert
  imod Hcert $$ %gBoot %r %γb %ρ %cfg %gx %γA %π0
      %bh %ci %lgh %γr %k0 %lw %γl %D Hcl HcertD [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog Hkv
    with #Hlive
  · ipureintro; exact ⟨hlim.1, hlim.2, hm, hraft, hpre, hai0, hc0, hch0, hlog0, hmt⟩
  imodintro
  iexists openSeedHkI γr k0 γA π0 (bootP (storage.openLimit cfg))
  isplitr
  · ipureintro
    exact fun γB => srvHkRowPropI_openSeedI γr k0 γA π0 (bootP (storage.openLimit cfg)) hH
      (metaIdx D) (metaIdx_of_metaIs hm) γB
  isplitr
  · ihave #Hhk := openSeed_hooksWriter_rtI (gBoot := gBoot) (openTag r (uint.nat (metaIdx D)))
      hOn hSave hPut hUR hID hName hSafe
      γA π0 ci (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) bh lgh hP hH γr k0 lw γl Ir Q hQ
      $$ [Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog]
    · rw [hcl]; iframe Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog
    iExactEq Hhk; rw [hcl]
  isplitr
  · iintro !> %i0 %γB Hq
    imodintro
    ihave ⟨Hq, #Hlast0⟩ := srvFloor_open π0.q D π0.m0 hm $$ Hq
    iframe Hq
    isimp only [pendingMd, BModeF.at, kbIcMR]
    iexists savedLast π0.q (uint.nat (metaIdx D))
    isplitr; · ipureintro; intro _; infer_instance
    isplitl
    · iunfold savedLast; iframe Hlast0; ipureintro; exact Nat.le_refl _
    iintro !> ⟨%path, %hns⟩
    ihave #Hobs := Hlive $$ %γB %path %hns
    let bk : mvcc.KBReal := bootKB γB null gx (storage.openLimit cfg)
    have hbkP : bk.P = bootP (storage.openLimit cfg) := bootKB_P_eq γB null gx (storage.openLimit cfg)
    have hP' : ciKeys bk.P := by rw [hbkP]; exact hP
    have hpRB : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true := schema.kb_RB bk
    have hns' : bk.γB.db.ns = dbNs path := hns
    ihave #Hlaw := restartCommitLaw_of_hkSavedRows c γc γb ρ r γr k0 γA π0 bk (Ir γB) (Q γB)
      (writerLink (srvLink γr.raft.raft lw) γr k0 γl) (1 : Qp).half.half path hns' hP' hpRB hc hpin D hm
      $$ [$Hlog $Hcl $Hinv]
    · iintro !>; rw [hbkP]; iExactEq Hobs; rfl
    rw [← hbkP]
    iExactEq Hlaw; rfl
  · iintro !> %γB Hls
    have hmi : metaIdx D = π0.m0.1 := metaIdx_of_metaIs hm
    rw [← hkbP0]
    iapply srvPrI_recv γr k0 kb0 D π0.m0.1 π0.ls hpre hai0 hc0 hch0 hlog0
    rw [← hmi]
    iframe Himg Hlog Hkv Hls

/-- I-B, I-L, I-F. **Narrowed `openCertBRRt` gives `bootOpenLawRFPTM` for `pendingMd`** (recovery arm). -/
theorem openCertBRRt_bootOpenLawRFPTM
    (c : DataNU) (L : GooseLocalGS GF) (γc γb ρ : GName) (r : Option Nat)
    (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hQ : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBRRt c L -∗ bootClosed γb -∗
      dbCertS c.γ r D -∗
      srvRaftLogInv (GF := GF) γr.raft -∗ kvInv (GF := GF) γr.raft γr.kv -∗
      bootOpenLawRFPTM c.cl (fun gBoot γA => ciSaved gBoot c.cl γA)
        (rtMeta c.cl (openTag r (uint.nat (metaIdx D))))
        (bootP (storage.openLimit cfg))
        (fun γA π0 _ => pendingMd c γc γb ρ r γA π0 (1 : Qp).half.half gic gout γt) D
        (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q
        (fun γ => srvPrI γr k0 γ.ph.ls)
        (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D) (Hk γB)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hcert #Hcl #HcertD #Hlog #Hkv
  ihave #Hrp := openCertBRRt_bootOpenLawRPTM c L γc γb ρ r gic gout γt cfg γr k0 lw γl Ir Q D
    hOn hSave hPut hUR hID hName hSafe hQ hlim hfacts $$ Hcert Hcl HcertD Hlog Hkv
  iunfold bootOpenLawRPTM at Hrp
  iunfold bootOpenLawRFPTM
  iintro !> %gBoot %γA %π0 %gx %bh %ci %lgh %hm #H1 #H2 #H3 #H4 #H5 #H6 #H7 #H8
  imod Hrp $$ %gBoot %γA %π0 %gx %bh %ci %lgh %hm H1 H2 H3 H4 H5 H6 H7 H8 with ⟨%Hk, %hHk, #Hhk, #Hkb, #Hsd⟩
  imodintro
  iexists Hk
  iframe Hhk Hsd
  isplitr; · ipureintro; exact hHk
  iintro !> %_ %i0 %γB Hq
  iapply Hkb $$ %i0 %γB Hq

end narrowedOpenCert

end Skel
end etcd_dist
end EtcdGrove
end Perennial

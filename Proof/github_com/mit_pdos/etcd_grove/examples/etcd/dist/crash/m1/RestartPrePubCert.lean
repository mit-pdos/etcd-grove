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
  icases Ho with ⟨HW, HPk, Hva, Hdls, Hhk, Hrb, Hfkd, %hwfS⟩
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
      ipureintro; exact hwfS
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
    exact hDclm.1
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

end narrowedOpenCert

end Skel
end etcd_dist
end EtcdGrove
end Perennial

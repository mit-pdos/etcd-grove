/- Lean-first (no Rocq counterpart).

**Selected restart caller-to-`start` bridge & guarded-row handoff (`RestartStartBridgeLinked`)**:
connects our real guarded restart caller (`RestartCallerLinked`, ZERO `openCertBRRt`/`openCertBRSel`
assumptions!) and flat `restartOpenGateInv` + timeless `restartLendInv` (`RestartCommitWireLinked`)
directly to:
* **zeldovich-4's `start` family parameters (`RunCrRestartLinked.EtcdServer.wp_startCrRestart`,
  `AuthCompRowsL.srvBuiltRCL` / `isServerBuiltCL`)** (#92 7713636164),
* **codex-1's guarded snapshot row (`WriterTimerReturnLinked.SnapshotRow.guarded` / `packGuarded`),
  `WriterIncomingHooks.heldClaimRow`, and `WriterHookNames.hookWithNames`** (#92 7711945883,
  7712102904, 7712591188, 7712644139, 7713688379).

Contents:
1. `srvBuiltRCLRt_eq_srvBuiltRCL`: exact definitional equality between `NewServerRestartCoreSelRtSpec`'s
   `srvBuiltRCLRt (some L)` and `AuthCompRowsL.srvBuiltRCL (some L)` at the same channel, backend and held-lock families.
2. `restartBootSeed` (`MirS`, carrying persistent `monoNatLbOwn gBoot 0`, `bootSeal gBoot γ.m0.1`,
   `committedAtTerm`, and `1 ≤ uint.Z c → 1 ≤ uint.Z γn.t0`) and `restartBootSeed_runSeedLaw`
   discharging `runSeedLaw (savedMirK gBoot) (restartBootSeed gBoot)`.
3. `crRestartMSt` + `crRestartMSt_hMS`: discharges the exact `MSt`/`hMS` pair required by
   `EtcdServer.wp_startCrRestart` (`∀ tag, srvMetaSnap cl γ (crRestartTMt lw IrB QB cl tag) ∗ MirS γ γn`)
   from `γ.rd = true` via `bootstrapBackend.metaSnap_rdTrue_TM` (linked with real `backend.*`/`schema.*`).
4. `savedHook_to_crHookWithNames`: upgrades `savedHookQ q` on `crRestartTMt lw IrB QB cl tag` directly
   into `hookWithNames γA (crHookAt srvCITriple q)` (at initial apply names `δ := γA`).
5. `boot_storageRMP_preH`: distinct-`Pkh` (`heldClaimRow (rtMeta cl tag) lw Ir Q γA`) +
   `mvcc.preNewImageWit` + `mvccStorageForPre` twin of `boot_storageRMP`, preserving `isBackendS ... Pk Pkh`
   and `isStopChansM ... Pkh`.
6. `restartOpenGateInv_bootRelease_bridge`: releases Interval 1A (`restartOpenGateInv_release`) on the
   output of `dataR.bootstrapBackend.specRtWired` (`RestartCallerLinked`), unlocking `bootBackendRowsRXQSG` ->
   `bootBackendRowsRXQS` (keeping `monoNatLbOwn gBoot 0`), `newPostKMGInH` -> `newPostKMInH`, and
   `srvHkRowPropIG` -> `srvHkRowPropI` (for `srvFreezeCert`), while returning `restartLendInv`, `token γret`,
   and the remaining `lw (1/8)` share for `crPublish`.
7. `bootStorage_to_guardedRow`: bridges `mvccApi_New_wp_proofT` (`TimerSlot.callerShare = 3/4` +
   `TimerSlot.observing`) + `restartOpenGateInv_to_kvs` (timer withdrawal wand) +
   `restartOpenGateInv_crPublish` (`lendRead lw false` + `unbumpWit lw` + `token γret`) +
   `restartLendInv_retire_postPub_lendRead` + `ghostVar p (1/2) ρ` directly into `mvccBackend γm (1/2)` +
   `inv shareN (srvShare γm d γlk)` + `(SnapshotRow.guarded p hSnap).be s E lw` via `SnapshotRow.packGuarded`.
8. `consInv_crLink_at` & `envAus_crRestartChan`: proves `apply.envAus E (crRestartChan γA lw)` over
   `crLink`.
9. `restartRunLoad_of_mirK`: proves `ciLoadSupC (ciSavedAt gBoot ...)` from `ciLoadSup` + `savedMirK gBoot`
   (matching `CISaved.ciLoadSup_get_saved`).
10. `EtcdServer.wp_startCrRestart_saved`: instantiates `RunCrRestartLinked.EtcdServer.wp_startCrRestart`
    directly with `savedMirK gBoot`, `restartBootSeed gBoot`, `crRestartMSt`, `crRestartMSt_hMS`,
    `savedMirK_kit`, `savedMirK_next`, `runRtCLaw_saved`, `restartBootSeed_runSeedLaw`, and
    `SnapshotRow.guarded p backend.backend.wp_Snapshot`.

Linking tier (`*Linked`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCommitWireLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerRestartCoreSelRtSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RunCrRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterTimerReturnLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingHooks
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SavedHookRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISavedGH
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStoreM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieChan
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewTimer.Results

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend storage
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-! ### 1. Exact definitional alignment between `srvBuiltRCLRt` and `AuthCompRowsL.srvBuiltRCL` -/

theorem srvBuiltRCLRt_eq_srvBuiltRCL (L : SrvLent GF) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat)
    (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (N : Nat) (LW : IProp GF) (Lk : TLink GF) (PrW : GMap GoString backend.BktData → IProp GF)
    (qo : Option Qp) (TMs : TMFam GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF) (MS : IProp GF)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    srvBuiltRCLRt (some L) C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh =
      srvBuiltRCL (some L) C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS
        Chan be TMh := rfl

/-! ### 2. Persistent boot seed `restartBootSeed` (`MirS`) and `runSeedLaw` -/

/-- I-L, I-B. Persistent saved-CI restart boot seed (`MirS`) for `EtcdServer.wp_startCrRestart`:
bundles `monoNatLbOwn gBoot 0` (the boot cursor lower bound), `bootSeal gBoot γ.m0.1`,
`uint.nat γ.m0.1 ≤ γn.a0.length`, and the restored commit certificate (`committedAtTerm` + term
positivity). -/
def restartBootSeed (gBoot : GName) (γ : ApplyNames) (γn : RNNames GF) : IProp GF :=
  iprop(monoNatLbOwn gBoot 0 ∗
    bootSeal gBoot γ.m0.1 ∗
    ⌜uint.nat γ.m0.1 ≤ γn.a0.length⌝ ∗
    (⌜γn.a0.length = 0⌝ ∨ ∃ c : w64, committedAtTerm γn.node.cl srvClusterN γn.t0 c ∗
      ⌜(γn.a0.length : Int) ≤ uint.Z c ∧ (1 ≤ uint.Z c → 1 ≤ uint.Z γn.t0)⌝))

instance restartBootSeed_persistent (gBoot : GName) (γ : ApplyNames) (γn : RNNames GF) :
    Persistent (restartBootSeed (GF := GF) gBoot γ γn) := by
  unfold restartBootSeed; infer_instance

/-- I-L, I-B. `restartBootSeed gBoot` discharges `runSeedLaw (savedMirK gBoot)` for every prefix
`A <+: γn.a0` of the backend's ghost log. -/
theorem restartBootSeed_runSeedLaw [HasExt reflectExt] (gBoot : GName) :
    runSeedLaw (GF := GF) (savedMirK gBoot) (restartBootSeed gBoot) := by
  intro γ γn A hpre
  iintro ⟨Hloop, #Hseed⟩
  iunfold restartBootSeed at Hseed
  icases Hseed with ⟨#Hlb0, #Hseal, %hm0le, (%H0 | ⟨%c, #Hcat, %hc, %htpos⟩)⟩
  · have hA0 : A.length = 0 := by have := hpre.length_le; omega
    have hpos : 0 < max A.length γn.a0.length → γn.t0 ≠ W64 0 := by omega
    have ha0 : uint.Z γ.m0.1 ≤ (γn.a0.length : Int) := by have := uint_nat_eq γ.m0.1; omega
    iapply savedMirK_seed gBoot γn A γ.m0.1 hpos ha0
    iframe Hloop Hseal; ileft; ipureintro; exact H0
  · have hpos : 0 < max A.length γn.a0.length → γn.t0 ≠ W64 0 := by
      intro h
      have hlen : 0 < γn.a0.length := by have := hpre.length_le; omega
      have hc1 : 1 ≤ uint.Z c := by omega
      have ht1 : 1 ≤ uint.Z γn.t0 := htpos hc1
      intro hz; rw [hz] at ht1; revert ht1; word
    have ha0 : uint.Z γ.m0.1 ≤ (γn.a0.length : Int) := by have := uint_nat_eq γ.m0.1; omega
    iapply savedMirK_seed gBoot γn A γ.m0.1 hpos ha0
    iframe Hloop Hseal; iright; iexists c; iframe Hcat; ipureintro; exact hc

/-! ### 3. `MSt` and `hMS` for `EtcdServer.wp_startCrRestart` (all tags via `metaSnap_rdTrue_TM`) -/

/-- I-L, I-B. Persistent `MSt` bundle for `EtcdServer.wp_startCrRestart`: holds `γ.rd = true`,
`isPkgInit etcdserver`, `inv applyN (consInv γ TRow.triv (crLink γr lw k0 γil))`, and the caller's
persistent seed `MirS γ γn`. -/
def crRestartMSt (gBoot : GName) (γr : ReadNames) (lw γil : GName) (k0 : Nat)
    (MirS : ApplyNames → RNNames GF → IProp GF)
    (cl : Cluster) (γ : ApplyNames) (γn : RNNames GF) : IProp GF :=
  iprop(⌜γ.rd = true⌝ ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    inv applyN (consInv γ TRow.triv (crLink γr lw k0 γil)) ∗
    MirS γ γn)

instance crRestartMSt_persistent (gBoot : GName) (γr : ReadNames) (lw γil : GName) (k0 : Nat)
    (MirS : ApplyNames → RNNames GF → IProp GF) [∀ γ γn, Persistent (MirS γ γn)]
    (cl : Cluster) (γ : ApplyNames) (γn : RNNames GF) :
    Persistent (crRestartMSt (GF := GF) gBoot γr lw γil k0 MirS cl γ γn) := by
  unfold crRestartMSt; infer_instance

/-- I-L, I-B. Exact `hMS` law required by `RunCrRestartLinked.EtcdServer.wp_startCrRestart`:
splits `crRestartMSt` into `∀ tag, srvMetaSnap cl γ (crRestartTMt lw IrB QB cl tag)` (discharged
for EVERY tag from `γ.rd = true` via `bootstrapBackend.metaSnap_rdTrue_TM`) and `MirS γ γn`. -/
theorem crRestartMSt_hMS
    (gBoot : GName) (γr : ReadNames) (lw γil : GName) (k0 : Nat)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF) [∀ γ γn, Persistent (MirS γ γn)] :
    ∀ cl γ γn,
      crRestartMSt (GF := GF) gBoot γr lw γil k0 MirS cl γ γn ⊢
        (∀ tag : Option Nat, srvMetaSnap (GF := GF) cl γ (crRestartTMt lw IrB QB cl tag)) ∗
        MirS γ γn := by
  intro cl γ γn
  iintro #H
  iunfold crRestartMSt at H
  icases H with ⟨%hrd, #Hepkg, #Hinv, #HmirS⟩
  iframe HmirS
  iintro %tag
  iunfold srvMetaSnap
  iapply bootstrapBackend.metaSnap.rowsAt_TM
    (bootstrapBackend.metaSnap_rdTrue_TM backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange)
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket)
    (crRestartTMt lw IrB QB cl tag) γ hrd (crLink γr lw k0 γil)
  iframe Hinv Hepkg

/-! ### 4. Hook upgrade `savedHookQ q` -> `hookWithNames γA (crHookAt srvCITriple q)` -/

/-- I-L. Upgrade `savedHookQ q` (from `NewServer`'s `wp_postlock_savedQ_ci`) on `crRestartTMt` directly
to `hookWithNames γA (crHookAt srvCITriple q)` at initial apply names `δ := γA` (codex-1 #92 7712102904,
z4 `RunCrRestartLinked.lean:77`). -/
theorem savedHook_to_crHookWithNames (q : Qp) (γA : ApplyNames) (ci : Loc) (cl : Cluster)
    (tag : Option Nat) (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) (γB : backend.BNames) (P : backend.BParams)
    (f : val) :
    savedHookQ (GF := GF) q γA ci cl
        (crRestartTMt lw IrB QB cl tag γA.ph γB P iprop(True) (fun _ => iprop(True))) lw f ⊢
      hookWithNames γA (crHookAt srvCITriple q) γA ci cl
        (crRestartTMt lw IrB QB cl tag γA.ph γB P iprop(True) (fun _ => iprop(True))) lw f := by
  have heq : γA = γA.withPh γA.ph := by cases γA; rfl
  iintro #H
  iunfold hookWithNames
  rw [ite_eq_left heq]
  iunfold crHookAt
  rw [← savedHookQ_eq_hookAt]
  iframe H
  ipureintro
  intro mm
  iintro Hrt
  iunfold crRestartTMt at Hrt; iunfold rtClaimRow at Hrt; iunfold rtMeta at Hrt
  icases Hrt with ⟨Hk, ⟨HIr, Hbw⟩, HQ, HL⟩
  iframe Hbw
  iintro Hbw
  iunfold crRestartTMt; iunfold rtClaimRow; iunfold rtMeta
  iframe Hk HIr Hbw HQ HL

/-! ### 5. `boot_storageRMP_preH`: distinct-`Pkh` + `preNewImageWit` + `mvccStorageForPre` -/

/-- I-B, I-L, I-S. Distinct-`Pkh` + `mvcc.preNewImageWit` + `mvccStorageForPre` twin of `boot_storageRMP`:
consumes `newPostKMInH` (at distinct `Pk` and `Pkh`, e.g. `rtClaimRow` vs `heldClaimRow`) and splits
`bViewC` + `fkCl` into `mvcc.preNewImageWit bk D` (for `restartOpenGateInv_release`) and
`mvccStorageForPre bk (Pk bk.γB) L c u D` (for `mvccApi_New_wp_proofT`), while preserving
`isBackendS ... Pk Pkh` and `isStopChansM ... Pkh` (for `srvStopChansM`). -/
theorem boot_storageRMP_preH
    (hT : threadBound GF ≤ backend.rdPoolN) (N : Nat) (hrb : receiptBound GF ≤ N + 1)
    (bk : mvcc.KBReal) (Pk Pkh : backend.BNames → IProp GF) (D : backend.Data)
    (E₁ : apply.AEnv GF) (γbe : GName)
    (hbp : mvcc.bridgeParams bk.P) (hlp : mvcc.leaseParams bk.P) (hcm : bk.cm = true)
    (L : mvcc.Log) (c : Int) (u : Bool) (t : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    mvcc.api.mvccImage D L c u ∗
      newPostKMInH bk.γB bk.P (fun _ => mvcc.api.mvccW bk.gx) Pk Pkh (bootLeft N) bk.be D t Pr Hk ∗
      mvcc.api.mvccWReg bk.gx ∗ mvcc.rbUpdAll (Pr bk.γB) ∗
      □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized γ' bk.P b') ∗
      dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey bk) ⊢ |={⊤}=>
    ∃ γp : WTNames,
      □ (∀ E : apply.AEnv GF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) ∗ srvWTAt γp.cnt (W64 0) ∗
      srvWTReg γp ∗ srvWTStockInv γp.cnt bk ∗
      mvcc.preNewImageWit bk D ∗
      mvcc.api.mvccStorageForPre bk (Pk bk.γB) L c u D ∗
      backend.isBackendS bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pkh bk.γB) iprop(True) bk.be (Pr bk.γB) (Hk bk.γB) ∗
      backend.isStopChansM bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) bk.be t (Pr bk.γB) ∗
      backend.plHook bk.γB func.nil ∗ backend.rbOwn bk.γB (backend.rbData bk.P D) ∗
      backend.bkRPool bk.γB bk.P bk.be ∗ backend.bOpen bk.γB backend.rdOpen ∗
      (backend.rdAuth bk.γB bk.P bk.be ∗ backend.rbClaimToks bk.γB bk.P (fun n => ¬ membership.memberBkts n) ∗
        backend.rbNoClaim bk.γB bk.P membership.memberBkts) ∗
      backend.bOpen bk.γB (1 : Qp).half ∗ apply.bkRT bk ∗ ownToks bk.γB.wb 5 ∗ apply.bkRT bk ∗
      backend.okCl bk.γB bk.P D := by
  iintro ⟨Him, Hnew, Hreg, #HU, #Hsz, Hq⟩
  iunfold newPostKMInH at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendS_isBackend bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pkh bk.γB) iprop(True) bk.be (Pr bk.γB) $$ HnBS
  ihave HnRB' : backend.rbOwn bk.γB (backend.rbData bk.P D) $$ [HnRB]
  · iunfold backend.rbOwn; iapply backend.rbOwnIn_part $$ HnRB
  imod bootRdToks_split hT ⊤ bk.γB bk.P bk.be $$ HnRd with ⟨#HnPool, HrtM, HnRA, HnRT⟩
  ihave HnTok := (backend.rbClaimToks_set bk.γB bk.P (fun _ => True)
    (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HnTok
  icases (backend.rbClaimToks_split bk.γB bk.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ HnTok with ⟨HnTokM, HnTok⟩
  imod backend.rbClaimToks_noClaim bk.γB bk.P membership.memberBkts ⊤ $$ HnTokM with #HnNC
  icases mvcc.api.etcdStorage_openM.of_parts_pre bk (Pk bk.γB) D L c u (Pr bk.γB) hbp hlp hcm
    $$ [$HnV $HnFk] with ⟨Hwit, HopenW⟩
  iunfold bootLeft at HK
  icases HK with ⟨HnWb, Ho⟩
  icases (backend.bOpen_one_pool bk.γB).1 $$ Ho with ⟨Ho, Hop, Hos⟩
  have hS := backend.rdStockN_val
  rw [show backend.rdStockN = ((backend.rdStockN - 2) + 1) + 1 by omega]
  icases (backend.bigSepL_replicate_add _ ((backend.rdStockN - 2) + 1) 1).1 $$ Hos with ⟨Hos, HoA⟩
  icases (backend.bigSepL_replicate_add _ (backend.rdStockN - 2) 1).1 $$ Hos with ⟨Hos, HoM⟩
  rw [List.replicate_one]
  icases BigSepL.bigSepL_cons.1 $$ HoA with ⟨HoA, -⟩
  icases BigSepL.bigSepL_cons.1 $$ HoM with ⟨HoM, -⟩
  rw [show N + 7 = N + (2 + 5) by omega]
  icases (ownToks_add (2 + 5) N bk.γB.wb).1 $$ HnWb with ⟨HwN, Hw7⟩
  icases (ownToks_add 5 2 bk.γB.wb).1 $$ Hw7 with ⟨Hw2, Hw5⟩
  icases (ownToks_add 1 1 bk.γB.wb).1 $$ Hw2 with ⟨Hwa, Hwb⟩
  let E₂ : apply.AEnv GF := { E₁ with γbe := γbe, BkTie := srvBkTie bk }
  imod srvWTPool_alloc E₂ N ⊤ hrb $$ [Hq HwN HrtM HoM] with
    ⟨%γp, #Hpool, #Hat0, ⟨%d0, %Hd0, #Hstock⟩, Hrg⟩
  · iunfold srvWTStock
    iexists bk
    iframe Hq HwN
    isplitr; · ipureintro; rfl
    isplitl [HrtM HoM]
    · iunfold apply.bkRT; iframe HrtM HoM
    iunfold srvWTBk
    isplitr
    · iexists _, _, _; iexact HnB
    ipureintro; exact hbp.2.1
  have hd0 : d0 = bk := srvBkTie_inj d0 bk Hd0.symm
  subst hd0
  ihave #Hsup := wbSupply_of_stock E₂ γp d0 $$ [$Hpool $Hstock]
  imod HopenW $$ [Hsz Him HnB HnPool HnRT HnDl HnSr Hreg HU Hwa Hwb Hsup Hos]
    with ⟨Hsto, HrtA, HrtX⟩
  · rw [mvcc.api.etcdStorage_rest]
    iframe Hsz Him HnB HnPool HnRT HnDl HnSr Hreg HU Hsup Hos
    unfold backend.wbTok
    iframe Hwa Hwb
  ihave ⟨HbkP, HoX, HoB⟩ := backend.bkRPool_intro d0.γB d0.P d0.be $$ [$HnPool $Hop]
  imodintro
  iexists γp
  iframe Hat0 Hrg Hstock Hwit Hsto HnBS HnSC HnH HnRB' HbkP HoB HnRA HnTok HnNC Ho Hw5
  isplitr
  · iintro !> %E %hE
    rw [srvWTPool_congr E E₂ γp hE]
    iexact Hpool
  iunfold apply.bkRT; iframe HrtA HoA HrtX HoX HnOk

/-! ### 6. Guarded Interval 1A release bridge (`dataR.bootstrapBackend.specRtWired` -> un-guarded) -/

/-- I-B, I-L, I-S, I-W. Releases the Interval 1A gate (`restartOpenGateInv_release`) on the winning
backend from `dataR.bootstrapBackend.specRtWired` (`RestartCallerLinked`):
consumes `restartOpenGateInv`, `γpre (1/2) false`, `γcl (1/2) none`, `mvcc.preNewImageWit d D`,
`ck (1/4)`, and two `lw (1/8)` shares, and unlocks:
* `dghostVar γpre DFrac.discard true` (and `□ Rhk`),
* un-guarded `bootBackendRowsRXQS` (preserving `monoNatLbOwn gBoot 0` + `bootSeal`),
* un-guarded `backend.newPostKMInH` (preserving distinct `Pk := rtClaimRow` vs `Pkh := heldClaimRow`),
* un-guarded `srvHkRowPropI` (for `srvFreezeCert`),
* `restartLendInv γA ρ γret lw`, `token γret`, `dghostVar γst (1/2) none`, and
  `dghostVar γcl DFrac.discard (some (d, γst, γret, γs))`. -/
theorem restartOpenGateInv_bootRelease_bridge
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (gBoot : GName) (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (q : Qp) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (A0 : List EntryModel)
    (i0 : Fs.Ino) (r : Option Nat) (t : w64) (ρ γpre γcl lw γil : GName) (γs : KVSNames)
    (Rhk : IProp GF) (Ir : backend.BNames → IProp GF) (Hp : IProp GF)
    (Hk : backend.Data → IProp GF) (rd : Bool)
    (hγA : γA.ph = futPhys π0 d.γB)
    (hHk : srvHkRowPropIG d.P γr k0 γA.m0.1 γpre Hk) :
    let cl := γr.raft.raft.cl
    let Lk := crLink γr lw k0 γil
    let TM : TMFam GF := fun π γB P Ir' Q' => rtMeta cl r π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q'
    let TMh : TMFam GF := fun π γB P Ir' Q' mm =>
      iprop(rtMeta cl r π γB P Ir' Q' mm ∗ heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1)
    restartOpenGateInv γr γA π0 d.γB d.P d.gx ρ γpre γcl lw D A0 ∗
      dghostVar γpre (DFrac.own (1 : Qp).half) false ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) (none : GateRel) ∗
      □ (dghostVar γpre DFrac.discard true -∗ □ Rhk) ∗
      mvcc.preNewImageWit d D ∗
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
      bootBackendRowsRAtXQSG Rhk cfg bk gBoot TM γA q cil d cl t Hp (Lk := Lk) (rd := rd) ∗
      backend.newPostKMGInH (fun _ => restartPreGate d.P D γpre) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
        (fun γB => batchLockInv γA (TMh γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
        (bootLeft (2 ^ 48 - 1)) d.be D (some i0)
        (fun _ => srvPrI γr k0 γA.ph.ls) (fun _ => Hk) ={⊤}=∗
    ∃ (γst γret : GName),
      dghostVar γpre DFrac.discard true ∗
      dghostVar γcl DFrac.discard (some (d, γst, γret, γs) : GateRel) ∗
      restartLendInv γA ρ γret lw ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) ∗
      token γret ∗
      bootBackendRowsRAtXQS cfg bk gBoot TM γA q cil d cl t Hp (Lk := Lk) (rd := rd) ∗
      monoNatLbOwn gBoot 0 ∗
      newPostKMInH d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
        (fun γB => batchLockInv γA (TMh γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
        (bootLeft (2 ^ 48 - 1)) d.be D (some i0)
        (fun _ => srvPrI γr k0 γA.ph.ls) (fun _ => Hk) ∗
      □ (∀ (S : backend.Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
        □ ilCertI γr k0 (uint.nat γA.m0.1) (rbData d.P S) mm.1 -∗ □ Hk S) ∗
      ⌜⊢ iprop(□ ∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S)⌝ := by
  intro cl Lk TM TMh
  iintro ⟨#Hgate, Hpre, Hcl, #Hrhk, Hwit, Hck, Hlw1, Hlw2, Hrows, Hnew⟩
  ihave Hck' : dghostVar (futPhys π0 d.γB).ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) $$ [Hck]
  · rw [← hγA]; iexact Hck
  imod restartOpenGateInv_release γr γA π0 d ρ γpre γcl lw γs D A0 ⊤ (CoPset.subseteq_top)
    $$ [$Hgate $Hpre $Hcl $Hwit $Hck' $Hlw1 $Hlw2]
    with ⟨%γst, %γret, #HpreDisc, #HclDisc, #Hlend, Hst0, Htok⟩
  ihave #HRhk := Hrhk $$ HpreDisc
  ihave ⟨Hrows', #Hlb0⟩ := bootBackendRowsRAtXQSG_release Rhk cfg bk gBoot TM γA q cil d cl t Hp Lk rd $$ [Hrows] []
  · iexact Hrows
  · iintro !>; iexact HRhk
  ihave Hnew' := newPostKMGInH_release (fun _ => restartPreGate d.P D γpre) d.γB d.P
    (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
    (fun γB => batchLockInv γA (TMh γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
    (bootLeft (2 ^ 48 - 1)) d.be D (some i0) (fun _ => srvPrI γr k0 γA.ph.ls) (fun _ => Hk)
    $$ [Hnew] []
  · iexact Hnew
  · iintro !> %_; iunfold restartPreGate; iright; iexact HpreDisc
  imodintro
  iexists γst, γret
  iframe HpreDisc HclDisc Hlend Hst0 Htok Hrows' Hlb0 Hnew'
  isplitr
  · iapply hHk.1 $$ HpreDisc
  · ipureintro; exact hHk.2

/-! ### 7. Guarded snapshot row assembly (`bootStorage_to_guardedRow` via `SnapshotRow.packGuarded`) -/

/-- I-B, I-L, I-S, I-W. Direct handoff from `mvccApi_New_wp_proofT` (`TimerSlot.callerShare` = `3/4`
+ `TimerSlot.observing`) + `restartOpenGateInv_to_kvs` (timer withdrawal wand) +
`restartOpenGateInv_crPublish` (`latePub`, apply thread's `ghostVar nm.γlend (1/4) false`, `token γret`,
`unbumpWit`) + `restartLendInv` + `ghostVar p (1/2) ρ` directly into:
* `mvccBackend γm (1/2) (etcdStorage d) Pk` (for `srvKVInvsC` / `kvBk`),
* `inv shareN (srvShare γm d γlk)` (from the `1/4` split off `TimerSlot.callerShare`), and
* **`(SnapshotRow.guarded p hSnap).be s E lw`** (built via `codex-1`'s `SnapshotRow.packGuarded`)! -/
theorem bootStorage_to_guardedRow (hP : mvcc.api.persistent.law (GF := GF))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (p lw ρ γret g_t : GName)
    (d : mvcc.KBReal) (Pk : IProp GF) (nm : SrvLate)
    (htie : E.BkTie = srvBkTie d) :
    mvccBackend E.γ TimerSlot.callerShare (etcdStorage d) Pk ∗
      TimerSlot.observing E.γ d g_t ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
        srvRetired ρ -∗ TimerSlot.observing E.γ d g_t ={N}=∗
        mvccBackend E.γ TimerSlot.quarter (etcdStorage d) Pk) ∗
      restartLendInv γA ρ γret lw ∗
      token γret ∗
      latePub lw nm ∗
      ghostVar nm.γlend (1 : Qp).half.half false ∗
      unbumpWit lw ∗
      ghostVar p (1 : Qp).half ρ ∗
      srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d.be ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
      srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗
      dghostVar E.γlv (DFrac.own (1 : Qp).half) false ={⊤}=∗
    mvccBackend E.γ (1 : Qp).half (etcdStorage d) Pk ∗
      inv shareN (srvShare E.γ d E.γl) ∗
      (SnapshotRow.guarded p hSnap).be s E lw := by
  iintro ⟨HmB, Hobs, HretT, #Hlend, Htok, #Hlp, Hgl, Hub, Hp, Hbe, Hgbe, #Hro, Hpl, Hrt, Hlv⟩
  -- Split `TimerSlot.callerShare = 1/2 + 1/4`: `1/2` for `srvKVInvsC`/`kvBk`, `1/4` into `inv shareN (srvShare ...)`
  icases ((hP.2.2.2.2.2.2.2.2.2 E.γ (etcdStorage d) Pk).fractional (1 : Qp).half TimerSlot.quarter).1
    $$ HmB with ⟨HmB2, HmS⟩
  imod inv_alloc shareN ⊤ (srvShare E.γ d E.γl) $$ [HmS] with #Hsh
  · inext; iunfold srvShare; ileft; iexists Pk; iexact HmS
  -- Build the two `packGuarded` withdrawal wands from `restartLendInv_retire_postPub_lendRead` and `HretT`
  ihave HlendW : iprop(srvRetired ρ ={⊤}=∗ lendRead lw false) $$ [Htok]
  · iintro #Hretρ
    iapply restartLendInv_retire_postPub_lendRead γA ρ γret lw nm ⊤ (CoPset.subseteq_top)
    iframe Hlend Htok Hretρ Hlp
  ihave HtimerW : iprop(∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
      srvRetired ρ -∗ TimerSlot.observing E.γ d g_t ={N}=∗ srvShareQ E.γ d) $$ [HretT]
  · iintro %N %h1 %h2 #Hretρ Hobs'
    imod HretT $$ %N %h1 %h2 Hretρ Hobs' with Hq
    imodintro; iunfold srvShareQ; iexists Pk; iexact Hq
  icases SnapshotRow.packGuarded p lw ρ g_t E.γ d $$ [$Hp $HlendW $Hobs $HtimerW] with ⟨Hflag, Hown⟩
  imodintro
  iframe HmB2 Hsh
  iapply ((SnapshotRow.guarded p hSnap).view s E lw).2
  isplitl [Hbe Hgbe Hpl Hrt Hlv Hgl Hub]
  · iunfold srvBeOwnLent
    iexists d
    iframe Hbe Hgbe Hro Hpl Hrt Hlv Hsh Hub
    isplitr; · ipureintro; exact htie
    iunfold lendRead; iexists nm; iframe Hlp Hgl
  iframe Hflag
  iexists d
  iframe Hsh Hown
  ipureintro; exact htie

/-- The guarded backend from `bootStorage_to_guardedRow` supplies the `applyBuiltR` row
at the writer selected for this restart. -/
theorem guardedRow_to_crRestartRow (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (p lw : GName) :
    (SnapshotRow.guarded p hSnap).be s E lw ⊢ (crRestartRow p lw hSnap).be s E lw := by
  unfold crRestartRow
  rw [SnapshotRow.atWriter_be]

/-! ### 8. `consInv_crLink_at` and `envAus_crRestartChan` -/

/-- I-L. `consInv_writerLink_at` lifted to `crLink`: when `s.pending = true`, `crLink` excludes the
lent arm (so `ixLinkAt` is extracted cleanly for `srvApi.envAus_tie_link_at`). -/
theorem consInv_crLink_at (γA : ApplyNames) (Rw : TRow GF) (γr : ReadNames) (lw : GName)
    (k0 : Nat) (γil : GName) (nm : SrvLate) (s : ApplyState) (hp : s.pending = true) :
    latePub (GF := GF) lw nm ∗ consInv γA Rw (crLink γr lw k0 γil) ∗
      ghostVar γA.st (1 : Qp).half s ⊢
    ghostVar γA.st (1 : Qp).half s ∗ ixLinkAt γr.raft.raft nm s ∗
      (ixLinkAt γr.raft.raft nm s -∗ consInv γA Rw (crLink γr lw k0 γil)) := by
  iintro ⟨#Hlp, Hci, Hst⟩
  iunfold consInv at Hci
  icases Hci with ⟨%π, %l, %s0, %mi, %w, Hc, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold consLk at HL
  isimp only [crLink, writerLink, writeLink, revisionLink] at HL
  icases HL with (⟨⟨HB, -⟩, -⟩ | ⟨#He, ⟨(⟨HI, Hrev⟩ | ⟨%nm', #Hlp', Hlent⟩), Hw⟩, Hil⟩)
  · iexfalso; iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hlp $HB]
  · ihave ⟨Hix, Hback⟩ := srvLink_open (γA.withPh π) γr.raft.raft lw nm s $$ [HI]
    · isplitr
      · iexact Hlp
      iunfold consLk; iright; iframe He HI
    icases Hix with (⟨Hix, Hf, Hsl⟩ | Hlent)
    rotate_left
    · iunfold lentAt at Hlent
      icases Hlent with ⟨%h, -⟩
      exfalso; rw [hp] at h; exact absurd h (by decide)
    iframe Hst Hix
    iintro Hix
    ihave HL := Hback $$ %s [Hix Hf Hsl]
    · ileft; iframe Hix Hf Hsl
    iunfold consLk at HL
    icases HL with (⟨HB, -⟩ | ⟨-, HI⟩)
    · iexfalso; iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hlp $HB]
    iunfold consInv
    iexists π, l, s, mi, w
    iframe Hc Hr Hir
    isplitl [Hk Hs Hrest]
    · ileft; iunfold consInvAt; iframe Hk Hs Hrest
    iunfold consLk; iright
    isimp only [crLink, writerLink, writeLink, revisionLink]
    iframe He Hw Hil; ileft; iframe HI Hrev
  · iexfalso
    iunfold lentAt at Hlent
    icases Hlent with ⟨%h, -⟩
    rw [hp] at h; exact absurd h (by decide)

/-- I-L. `apply.envAus E (crRestartChan γA lw)` over `crLink` (since `envAus` is independent of
`KChan.loan`, `crRestartChan` shares `srvApi.envAus_tie_link_at` definitionally!). -/
theorem envAus_crRestartChan (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (E : apply.AEnv GF) (Fr : Prop) (hq : E.stq = (1 : Qp).half.half.half)
    [∀ l, Persistent (E.Nx l)] [∀ l, Timeless (E.Nx l)]
    [∀ c, Persistent (E.Cp c)] [∀ c, Timeless (E.Cp c)]
    (γA : ApplyNames) (Rw : TRow GF) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (nm : SrvLate) (hnm : nm.γs = E.γs) (hT : E.NxT = srvNxT γr.raft.raft lw) :
    kvStoreInvG (GF := GF) E.kv E.γ E.Nx E.Cp E.γs ∗ winTieRes E Fr ∗
      inv applyN (consInv γA Rw (crLink γr lw k0 γil)) ∗ latePub lw nm ⊢
      apply.envAus E (crRestartChan γA lw) :=
  srvApi.envAus_tie_link_at Hp Hr E Fr hq γA Rw γr.raft.raft lw nm hnm hT (crLink γr lw k0 γil)
    (fun s hp => consInv_crLink_at γA Rw γr lw k0 γil nm s hp)

/-! ### 9. Saved-CI `ciLoadSupC` from `savedMirK` -/

/-- I-L, I-B. `ciLoadSup` + `savedMirK gBoot` gives `ciLoadSupC (ciSavedAt gBoot ...)`
at the restored term, using the recovered-log bound supplied by `runLoadLaw`. -/
theorem restartRunLoad_of_mirK (gBoot : GName) (γ : ApplyNames) (γn : RNNames GF)
    (st : ApplyState) (rt : w64) (n : Nat)
    (hle : st.k = W64 0 → γ.m0.1 ≠ W64 0 → uint.Z γ.m0.1 ≤ (γn.a0.length : Int)) :
    ciLoadSup γn.node.cl γ st ∗ savedMirK gBoot γn rt n ⊢
      ciLoadSupC (ciSavedAt gBoot γn.node.cl γ.reg γ.dn) γn.node.cl γ st rt := by
  iintro ⟨#Hsup, #Hmir⟩
  iunfold savedMirK at Hmir
  icases Hmir with ⟨#HmirA0, -⟩
  iunfold ciLoadSupC
  iframe Hsup
  icases ciLoadSup_get_saved gBoot γn γ st rt n hle $$ [$Hsup $HmirA0] with (%hk0 | #Hsav)
  · ileft; ipureintro; exact stLoaded_self_of_k0 γ st hk0
  · iright; iintro !>; iunfold ciSaved at Hsav; iexact Hsav

/-! ### 10. Direct instantiation of `z4`'s `EtcdServer.wp_startCrRestart` with our saved-CI bridge -/

/-- I-L, I-B, I-S, I-W. Direct typechecked instantiation of `RunCrRestartLinked.EtcdServer.wp_startCrRestart`
using our `savedMirK gBoot`, `restartBootSeed gBoot`, `crRestartMSt`, `crRestartMSt_hMS`,
`savedMirK_kit`, `savedMirK_next`, `runRtCLaw_saved`, `restartBootSeed_runSeedLaw`, and
`SnapshotRow.guarded p backend.backend.wp_Snapshot`. -/
theorem EtcdServer.wp_startCrRestart_saved [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] [HasExt idIssueExt]
    (γil gBoot p lw : GName) (γr : ReadNames) (k0 : Nat) (qo : Option Qp) (L : SrvLent GF)
    (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (tag0 : Option Nat)
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptT (fun cl => crRestartTMt lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt gBoot)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag
      (fun cl j rt => srvRtCert cl j rt) (SnapshotRow.guarded p backend.backend.wp_Snapshot).be crRestartChan) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt gBoot)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag0
      (crRestartMSt gBoot γr lw γil k0 (restartBootSeed gBoot))
      crRestartChan (SnapshotRow.guarded p backend.backend.wp_Snapshot).be :=
  EtcdServer.wp_startCrRestart γil gBoot lw qo L δ IrB QB
    (SnapshotRow.guarded p backend.backend.wp_Snapshot) tag0
    (savedMirK gBoot) (fun cl j rt => srvRtCert cl j rt) (restartBootSeed gBoot)
    (crRestartMSt gBoot γr lw γil k0 (restartBootSeed gBoot))
    hmono hpri hrm hQ hAS
    (fun γ γn rtm n => savedMirK_kit gBoot γ γn rtm n)
    (fun γn old r m n => savedMirK_next gBoot γn old r m n)
    (runRtCLaw_saved gBoot)
    (restartBootSeed_runSeedLaw gBoot)
    (restartRunLoad_of_mirK gBoot)
    (crRestartMSt_hMS gBoot γr lw γil k0 IrB QB (restartBootSeed gBoot))

/-- Start the selected restart with the saved CI seed and the held row at each generation. -/
theorem EtcdServer.wp_startCrRestartH_saved [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] [HasExt idIssueExt]
    (γil gBoot p lw : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (γr : ReadNames) (k0 : Nat) (qo : Option Qp) (L : SrvLent GF)
    (δ : ApplyNames)
    (IrB : Option Nat → backend.BNames → IProp GF) (QB : Option Nat → backend.BNames → w64 → IProp GF)
    (tag0 : Option Nat)
    (hmono : SrvLent.monoOpt (some L)) (hpri : PrimaryLaw L)
    (hrm : ∀ tag : Option Nat, SrvLent.rmOptTH (fun cl => crRestartTMt lw IrB QB cl tag)
      (fun cl => crRestartTMht lw IrB QB cl tag) (some L))
    (hQ : ∀ tag γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB tag γ a ==∗ QB tag γ b))
    (hAS : ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt gBoot)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag
      (fun cl j rt => srvRtCert cl j rt) (crRestartRow p lw hSnap).be crRestartChan
      (crRestartTMht lw IrB QB)) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt gBoot)
      (hookWithNames δ (crHookAt srvCITriple (qo.getD (1 : Qp).half))) (crRestartTMt lw IrB QB) tag0
      (crRestartMSt gBoot γr lw γil k0 (restartBootSeed gBoot))
      crRestartChan (crRestartRow p lw hSnap).be (crRestartTMht lw IrB QB) :=
  EtcdServer.wp_startCrRestartH γil gBoot lw p hSnap qo L δ IrB QB tag0
    (savedMirK gBoot) (fun cl j rt => srvRtCert cl j rt) (restartBootSeed gBoot)
    (crRestartMSt gBoot γr lw γil k0 (restartBootSeed gBoot))
    hmono hpri hrm hQ hAS
    (fun γ γn rtm n => savedMirK_kit gBoot γ γn rtm n)
    (fun γn old r m n => savedMirK_next gBoot γn old r m n)
    (runRtCLaw_saved gBoot)
    (restartBootSeed_runSeedLaw gBoot)
    (restartRunLoad_of_mirK gBoot)
    (crRestartMSt_hMS gBoot γr lw γil k0 IrB QB (restartBootSeed gBoot))

end bridge

end Perennial.EtcdGrove.etcd_dist.Skel

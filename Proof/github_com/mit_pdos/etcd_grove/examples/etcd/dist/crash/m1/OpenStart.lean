/- Lean-first (no Rocq counterpart). I-B, I-F, I-L. **The first start's opener in the real order** (T3-open lead 3;
ledger 2026-12-13, "the opener in the real order"; codex-1 stage-1 review item 5).

codex-1's `startup_create_finalize` (`SrvLentStartup`) is the ghost rehearsal of the first batch with the payload owned
outside the commit invariant: it allocates the cap (`kbStageB_open`) and the generation pin (`batchGate_open`) after the
open. In the real order both must exist earlier: the open's crash mode fixes `KB := kbStageB c γc γb r` (so the cap `γc`
is named before `newFileM` runs), and the lock's row `Ir` and the hook certificate `Hk` are families fixed at the
`OpenBackend` call (so the generation pin's name `δ` is fixed before them). This module calls the same pieces in that
order:

1. `openStart_pre`: `kbStageB_open` (cap, the rest share into the payload at 0, `floorRowB`), `writeGate_open`, and the
   **pending** pin `gatePinPend δ` (allocated unset);
2. `wp_openStart`: `wp_openSeed` at the mode naming `γc`, with `Ir' γB := Ir γB ∗ gatePin δ γB γb`; the callback's
   fresh-names update sets the pending pin once, at the callback's actual `γB` (`openStart_snapCreate`);
3. its post: `gatePin δ γB γb` and `batchGate δ γB D` at the pinned `δ` (`batchGate_open`'s content);
4. the Meta commit runs through the commit invariant's seeded law (`cmtLastLawR`, whose `n < 2 → preCreateB` arm is the
   stage law's), and `Finalize` through `openStart_finalize` (`openSeed_finalizeStage`, then `batchGate_finalize` at the
   same `δ`).

`openStart_first` composes 1-3 from the born store's stage at 0 and `dsKBF`, given the caller's (FDB's) `newFileM` as a
function of the cap. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenSeed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

section pin
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-F. **The generation pin, pending**: the name `δ` of the lock generation's pin (`gatePin δ γB γb`), allocated
unset before the lock's row and the hook certificate are formed, so both name the same `δ`; set exactly once, at the
open's actual backend names (`gatePinPend_set`). -/
def gatePinPend (δ : GName) : IProp GF :=
  dghostVar δ (DFrac.own 1) (none : Option (GName × GName))

/-- I-F. A fresh pending pin. -/
theorem gatePinPend_alloc : ⊢ |==> ∃ δ : GName, gatePinPend (GF := GF) δ := by
  unfold gatePinPend
  exact dghostVar_alloc none

/-- I-F. Setting the pending pin, once, to the backend's hook-key name and the born stage name. -/
theorem gatePinPend_set (δ γb : GName) (γB : BNames) : gatePinPend (GF := GF) δ ⊢ |==> gatePin δ γB γb := by
  unfold gatePinPend gatePin Robust.dataPin
  iintro H
  imod dghostVar_update (some (γB.hkd, γb)) δ none $$ H with H
  imod dghostVar_persist δ 1 _ $$ H with H
  imodintro
  iexact H

/-- I-F. **The lock's row with the generation pin** at the backend's names (`metaTMR`'s `Ir`). -/
abbrev openStartIr (Ir : BNames → IProp GF) (δ γb : GName) (γB : BNames) : IProp GF :=
  iprop(Ir γB ∗ gatePin δ γB γb)

/-- I-F. **The open's post frame with the pin**: `snap_create`'s output at the pinned row, and the pin. -/
abbrev openStartK (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (δ γb : GName) (γB : BNames) : IProp GF :=
  iprop(snapOpenK cl γA π0 P D (openStartIr Ir δ γb) Q γB ∗ gatePin δ γB γb)

/-- I-F. **Step 1, before the open**: the born store's stage authority at 0 and its weak payload on a pre-`Create`
datum give the cap `γc` (`kbStageB_open`), the persistent write gate at `D`, and the pending pin. -/
theorem openStart_pre (c : DataNU) (γf γb : GName) (r : Option Nat) (D : Data) (hD : preCreateB D) :
    monoNatAuthOwn (GF := GF) γb 1 0 ∗ dsKBF c γf r D D ==∗ ∃ γc δ : GName,
      monoNatAuthOwn γb (1 : Qp).half 0 ∗ kbStageB c γc γb r D D ∗ floorRowB γf γc ∗
      writeGate γb D ∗ gatePinPend δ := by
  iintro ⟨Ha, HK⟩
  icases monoNatAuthOwn_halves γb 0 $$ Ha with ⟨Ha, Ha2⟩
  imod kbStageB_open c γf γb r D hD 0 (by omega) $$ [$Ha2 $HK] with ⟨%γc, HK, Hf⟩
  icases writeGate_open c γc γb r D D $$ HK with ⟨HK, #Hg⟩
  imod gatePinPend_alloc (GF := GF) with ⟨%δ, Hd⟩
  imodintro
  iexists γc, δ
  iframe Ha HK Hf Hg Hd

/-- I-F. **Step 3, after the open**: the pin set at the open's names and the write gate read before it give the batch
gate at the opened data (`batchGate_open`'s content, at the pinned `δ`). -/
theorem openStart_gate (δ γb : GName) (γB : BNames) (D : Data) :
    gatePin (GF := GF) δ γB γb ∗ writeGate γb D ⊢ batchGate δ γB D := by
  iintro ⟨#Hp, #Hg⟩
  iunfold batchGate
  iexists γb
  iframe Hp Hg

end pin

section seed
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- I-F, I-L. **`bootstrapBackend`'s fresh-names update with the pending pin** (`openSeed_snapCreate`'s, at the pinned
row): at the callback's actual `γB`, the pending pin is set to `(γB.hkd, γb)` and `snap_create` runs at the constant row
`fun _ => Ir γB ∗ gatePin δ γB γb`, which is `openStartIr Ir δ γb γB` at that `γB`; so no pin is claimed at any other
name. -/
theorem openStart_snapCreate (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (W : IProp GF)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (δ γb : GName) :
    ⊢ □ (∀ (π : ApplyPhys) (γB : BNames) (P : BParams) (D : Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        hkOwn γB (hkData P D) -∗ bFresh γB -∗
        hkOwn γB (hkData P D) ∗ bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) -∗
      (⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
      inv applyN (consInv (GF := GF) γA TRow.triv Lk) -∗ token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗ W -∗ (∀ γB : BNames, Ir γB) -∗ (∀ γB : BNames, Q γB π0.m0.1) -∗
      gatePinPend δ -∗
      -- (D67 step 2c) with the client's half of the committed hook keys in and its law out (`snap_create`'s)
      (srvLockQ π0.q π0.m0.1 -∗ ∀ γB : BNames, hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ openSeedPk cl γA π0 P (openStartIr Ir δ γb) Q γB ∗ openStartK cl γA π0 P D Ir Q δ γb γB ∗
        hkcLaw γB P W (openSeedPk cl γA π0 P (openStartIr Ir δ γb) Q γB)) := by
  iintro #HmS #Hpr #Hinv Hpd Hmt Hck HW HIr HQ Hpend HL %γB Hin
  imod gatePinPend_set δ γb γB $$ Hpend with #Hpin
  ispecialize HIr $$ %γB
  ihave HIr' : iprop(∀ _γ : BNames, Ir γB ∗ gatePin δ γB γb) $$ [HIr]
  · iintro %_; iframe HIr Hpin
  imod (snap_create (Rw := TRow.triv) cl γA π0 P D W hm hr hP hrs (Lk := Lk)
    (Ir := fun _ => iprop(Ir γB ∗ gatePin δ γB γb)) (Q := Q))
    $$ HmS Hpr Hinv Hpd Hmt Hck HW HIr' HQ HL %γB Hin with ⟨HW, HPk, HK, Hhl⟩
  imodintro
  iframe HW HPk Hhl
  iunfold openStartK
  iframe Hpin
  iunfold snapOpenK at HK
  iunfold snapOpenK
  iexact HK

set_option maxHeartbeats 800000 in
/-- I-B, I-F, I-L. **Steps 2-3: the open at the cap named before it, with the pinned row** (`wp_openSeed` at
`openSeedMd c γc γb r …`, `Ir' := openStartIr Ir δ γb`, the post frame `openStartK`): the post adds, at the open's
`γ`, the pin and the batch gate at the opened data. -/
theorem wp_openStart [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface)
    (c : DataNU) (γc γb δ : GName) (r : Option Nat) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (hP : ciKeys P) (W : IProp GF) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (K : BNames → IProp GF) (γr : ReadNames) (k0 : Nat)
    (Hk : BNames → Data → IProp GF) (D : Data) (hm : metaIs D π0.m0) (hpreD : bkImage.bkPreImage D)
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hcfg : storage.dbOpensOk ∧ storage.openMmapOk cfg ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      cfg.DataDir'.length < 2 ^ 60) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P (fun _ => W)
        (openSeedPk c.cl γA π0 P (openStartIr Ir δ γb) Q) (openSeedMd c γc γb r IC Out gic gout γt) -∗
      zapLoggerOk cfg.Logger' -∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') -∗
      ⌜EtcdVerifyOff (GF := GF)⌝ -∗
      hooksOk P (fun _ => W) (openSeedPk c.cl γA π0 P (openStartIr Ir δ γb) Q) h (openSeedPr γr k0 π0) Hk -∗
      □ (∀ γB : BNames, liveStageR c γb γB P W (openSeedPk c.cl γA π0 P (openStartIr Ir δ γb) Q γB) (openSeedPr γr k0 π0 γB) (Hk γB)) -∗
      writeGate γb D -∗
      srvRLogLb (GF := GF) γr.raft [] -∗ monoNatAuthOwn π0.ls (1 : Qp).half 0 -∗ srvLockQ π0.q π0.m0.1 -∗
      -- (D67 step 2c) with the client's half of the committed hook keys in and its law out
      (srvLockQ π0.q π0.m0.1 -∗ ∀ γB : BNames, hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ openSeedPk c.cl γA π0 P (openStartIr Ir δ γb) Q γB ∗ (K γB ∗ gatePin δ γB γb) ∗
        hkcLaw γB P W (openSeedPk c.cl γA π0 P (openStartIr Ir δ γb) Q γB)) -∗
      WP (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h)) {{ v,
        ∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
          ⌜v = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗
          srvFloorLast π0.q D ∗
          newPostKM γ P (fun _ => W) (openSeedPk c.cl γA π0 P (openStartIr Ir δ γb) Q) (fun γB => iprop(K γB ∗ gatePin δ γB γb)) b D
            (some i0) (openSeedPr γr k0 π0) Hk ∗
          cmtInvKc γ P W (openSeedPk c.cl γA π0 P (openStartIr Ir δ γb) Q γ) i0 (kbStageB c γc γb r) IC Out gic gout γt
            (Hk γ) (openSeedPr γr k0 π0 γ) ∗
          batchGate δ γ D }} := by
  iintro #Hpkg Hfile #Hzl Hg %Hvoff #Hh #Hst #Hwg #Hlb Hls HQ Hmk
  iapply wp_wand $$ [Hfile Hg Hls HQ Hmk]
  · iapply (wp_openSeed hOB cfg h c γc γb r IC Out gic gout γt γA π0 P hP W (openStartIr Ir δ γb) Q
      (fun γB => iprop(K γB ∗ gatePin δ γB γb)) γr k0 Hk D hm hpreD hpre hc0 Qc Qo hcfg)
      $$ Hpkg Hfile Hzl Hg %Hvoff Hh Hst Hlb Hls HQ Hmk
  iintro %v ⟨%b, %γ, %i0, %hv, #HLD, Hnew, #Hci⟩
  iunfold newPostKM at Hnew
  icases Hnew with ⟨H1, H2, ⟨HK, #Hpin⟩, H4⟩
  iexists b, γ, i0
  isplitr; · ipureintro; exact hv
  iframe HLD Hci
  isplitl [H1 H2 HK H4]
  · iunfold newPostKM
    iframe H1 H2
    ihave HKp : iprop(K γ ∗ gatePin δ γ γb) $$ [HK]
    · iframe HK Hpin
    isplitl [HKp]; · iexact HKp
    iexact H4
  iapply openStart_gate δ γb γ D
  iframe Hpin Hwg

/-- I-F, I-B, I-L. **Step 4, `Finalize` at the pinned generation**: over the open's commit invariant (any `Pr`, `Hk`),
the credit-free stage bump `0 → 2` (`openSeed_finalizeStage`: `Last Dc`, `Dc` kept), then `batchGate_finalize` at the
pin the open set: every later batch passes the gate of this generation. (The Meta commit before it runs through the
invariant's own law, the seeded `cmtLastLawR`.) -/
theorem openStart_finalize (c : DataNU) (γc γb γpf δ : GName) (r : Option Nat) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName) (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (q : Qp) (E : CoPset)
    (hE : (↑cmtN : CoPset) ⊆ E) :
    ⊢ cmtInvKc γ P W Pk i0 (kbStageB c γc γb r) IC Out gic gout γt Hk Pr -∗ gatePin δ γ γb -∗
      bOpen γ q -∗ notCrashed -∗ monoNatAuthOwn γb (1 : Qp).half 0 -∗ token γpf ={E}=∗
      bOpen γ q ∗ notCrashed ∗ monoNatAuthOwn γb (1 : Qp).half 2 ∗ preFinB γpf γb 2 ∗
      □ (∀ S : Data, batchGate δ γ S) := by
  iintro #Hci #Hp Ho Hnc Hb Ht
  imod openSeed_finalizeStage c γc γb γpf r IC Out gic gout γt γ P W Pk i0 Hk Pr q E hE
    $$ Hci Ho Hnc Hb Ht with ⟨Ho, Hnc, Hb, Hpf⟩
  icases batchGate_finalize δ γ γpf γb 2 (by omega) $$ [$Hp $Hpf] with ⟨Hpf, #Hg⟩
  imodintro
  iframe Ho Hnc Hb Hpf Hg

end seed

end Perennial.EtcdGrove.etcd_dist.Skel

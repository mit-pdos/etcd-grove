/- Lean-first (no Rocq counterpart).

**Restart-guard (`restartPendingGuard` / `restartPendingMd`) born-store helpers** (I-B, I-S, I-F, I-L;
Residual 1 of #92 7710059646, leaving `DataBornSel.lean` and all fresh callers untouched):
* `restartPendingGuard`: timeless 2-arm guard carrying
  `(dghostVar π.wr 1 false ∗ dghostVar γ.bt (1/2) false ∗ ghostVar π.mt (1/4) π.m0.1)` pre-swap
  and `∃ πs, ⌜πs.mt = π.mt ∧ πs.m0.1 = π.m0.1 ∧ πs.pend = π.pend⌝ ∗ ghostVar γ.cur q πs` post-swap.
* `restartPendingKB`, `restartPendingMd`, `selectedRestartWriterB`, `selectedRestartWriterB_sync`,
  `selectedRestartWriterB_forget`, `selectedRestartRunCode`, `selectedRestartActive`:
  exact twins of `pendingKB` / `pendingMd` / `selectedWriterB` / `selectedRunCode` / `selectedActive`
  (retiring identically via `restartPendingGuard_to_pendingGuard` + `writer_pending_rejoin`).
* `writer_restartPending_access_tok`: swaps Arm 1 (`wr ∗ bt ∗ mt`) for Arm 2 (`γ.cur q π`),
  returning all three pre-swap shares directly to `SetBackend.specNC`'s AU.
* `bornOpenGlue_selRt`, `bornRestart_syncFrames_selRt`, `bornROpen_swap0_rt`: initial open (`md0`)
  and first `SetBackend` swap (`SwapAu0`).
* `bornInstall_open_selRt`, `bornRestartRec_bundle_selRt`, `bornRun_swap_rt`, `bornRun_swap1_rt`:
  recovery rename/reopen (`bmJ`), retiring `ρ0` (exposing `#Hret : srvRetired ρ0` in `Qc` so
  callers can retire `ρ0`'s pre-pub/lend invariants too), and second `SetBackend` swap (`SwapAu1`).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-! ### Part 1: Restart-guard definitions (`restartPendingGuard`, `restartPendingKB`, `restartPendingMd`) -/

section restartPendingDefs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Restart pending/selected guard for one physical generation `π` at share `q` of `γ.cur`:
pre-swap carries `dghostVar π.wr 1 false ∗ dghostVar γ.bt (1/2) false ∗ ghostVar π.mt (1/4) π.m0.1`;
post-swap pins all `futPhys`-invariant physical fields (`mt`, `m0`, `pend`, `q`, `ck`, `ls`, `wr`,
`rk0`, `rs`, `bP`) alongside `ghostVar γ.cur q πs`, so `restartPendingGuard γ (futPhys π0 γB) q =
restartPendingGuard γ π0 q` definitionally. -/
def restartPendingGuard (γ : ApplyNames) (π : ApplyPhys) (q : Qp) : IProp GF :=
  iprop((dghostVar π.wr (DFrac.own 1) false ∗
      dghostVar γ.bt (DFrac.own (1 : Qp).half) false ∗
      ghostVar π.mt (1 : Qp).half.half π.m0.1) ∨
    ∃ πs : ApplyPhys,
      ⌜πs.mt = π.mt ∧ πs.m0 = π.m0 ∧ πs.pend = π.pend ∧
        πs.q = π.q ∧ πs.ck = π.ck ∧ πs.ls = π.ls ∧
        πs.wr = π.wr ∧ πs.rk0 = π.rk0 ∧ πs.rs = π.rs ∧ πs.bP = π.bP⌝ ∗
      ghostVar γ.cur q πs)

instance restartPendingGuard_timeless (γ : ApplyNames) (π : ApplyPhys) (q : Qp) :
    Timeless (restartPendingGuard (GF := GF) γ π q) := by
  unfold restartPendingGuard; infer_instance

/-- I-L. Forget the extra restart shares to recover `pendingGuard`. -/
theorem restartPendingGuard_to_pendingGuard (γ : ApplyNames) (π : ApplyPhys) (q : Qp) :
    restartPendingGuard (GF := GF) γ π q ⊢ pendingGuard γ π q := by
  unfold restartPendingGuard pendingGuard
  iintro (⟨Hwr, -, -⟩ | ⟨%πs, %heq, Hcur⟩)
  · ileft; iexact Hwr
  · iright; iexists πs; iframe Hcur; ipureintro; exact heq.1

/-- I-B, I-L. Crash payload guarded by `srvRetired ρ ∨ restartPendingGuard γ π q ∗ kbStageB ...`. -/
def restartPendingKB (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) (Dl Dn : Data) : IProp GF :=
  iprop(srvRetired ρ ∨ restartPendingGuard γ π q ∗ kbStageB c γc γb r Dl Dn)

instance restartPendingKB_timeless (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) (Dl Dn : Data) :
    Timeless (restartPendingKB (GF := GF) c γc γb ρ r γ π q Dl Dn) := by
  unfold restartPendingKB; infer_instance

/-- I-B, I-L. Crash mode `BModeF` at `restartPendingKB`, `kbStageIC`, and `pendingOut`. -/
def restartPendingMd (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) (gic gout γt : GName) : BModeF HasLC.hasLC GF :=
  .crash (restartPendingKB c γc γb ρ r γ π q) (kbStageIC c γb) (pendingOut ρ γc) gic gout γt (gqOf γt)
    rfl (fun _ _ => inferInstance)

/-- I-B, I-S. Step and sync laws for `restartPendingKB`. -/
theorem writer_restartPending_laws [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) :
    ⊢ kbStepI (restartPendingKB (GF := GF) c γc γb ρ r γ π q) (kbStageIC c γb) ∗
      kbSyncI (restartPendingKB c γc γb ρ r γ π q) (pendingOut ρ γc) :=
  writer_guard_laws c γc γb ρ r (restartPendingGuard γ π q)

end restartPendingDefs

section selectedRestartWriter
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L. Selected restart writer keeping `restartPendingKB` until durable replacement. -/
def selectedRestartWriterB (c : DataNU) (γb : GName) (r : GName × Ino × Option Nat × GName)
    (γB : BNames) (ρ : GName) (γ : ApplyNames) : IProp GF :=
  iprop(∃ (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (IC : Data → Data → IProp GF) (Hk : Data → IProp GF) (gic gout : GName),
    cmtInvKcH γB P W Pk Pkh Pr
      (restartPendingKB c r.2.2.2 γb ρ r.2.2.1 γ γ.ph (1 : Qp).half.half)
      IC (pendingOut ρ r.2.2.2) gic gout r.1 Hk)

instance (c : DataNU) (γb : GName) (r : GName × Ino × Option Nat × GName)
    (γB : BNames) (ρ : GName) (γ : ApplyNames) :
    Persistent (selectedRestartWriterB (GF := GF) c γb r γB ρ γ) := by
  unfold selectedRestartWriterB; infer_instance

/-- I-S, I-L. Retire a generation guarded by `restartPendingKB`, recovering full `applyThread`
and `#Hret : srvRetired ρ` (ready for `restartLendInv_retire_postPub` before `crSwap`). -/
theorem selectedRestartWriterB_sync (c : DataNU) (γf γc γb ρ ρ' γc' : GName) (r : Option Nat)
    (γ : ApplyNames) (s : ApplyState) (Rw : TRow GF) (Lk : TLink GF)
    (γB : BNames) (i0 : Fs.Ino) (γt : GName)
    (D : Data) (u j : Nat) (hu : u ≤ j) (hj : uint.nat (metaIdx D) = j) :
    inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ (1 : Qp).half.half s ∗
      selectedRestartWriterB c γb (γt, i0, r, γc) γB ρ γ ∗ token γt ∗ notCrashed ∗
      srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ □ (⌜0 < j⌝ → floorNz γf) ⊢
      |={Fs.osAuMask ∖ ↑dataBN}=> token γt ∗ notCrashed ∗ applyThread γ s ∗ srvRetired ρ ∗
        ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗ kbStageB c γc' γb (some j) D D ∗
          floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  iintro ⟨#Hi, Hs, #Hc, Ht, Hnc, Hl, Hfloor, #Hcl, #Hd, Hl', Hc', #Hnz⟩
  iunfold selectedRestartWriterB at Hc
  icases Hc with ⟨%P, %W, %Pk, %Pkh, %Pr, %IC, %Hk, %gic, %gout, #Hc⟩
  iunfold cmtInvKcH at Hc
  icases Hc with ⟨-, -, -, -, -, -, #Hlast⟩
  imod writer_payload_access γB P W Pk Pkh Pr i0
      (restartPendingKB c γc γb ρ r γ γ.ph (1 : Qp).half.half) γt Hk _ writer_install_mask
      $$ [$Hlast $Ht $Hnc] with ⟨Hnc, %Dl, %Dn, HK, Hback⟩
  iunfold restartPendingKB at HK
  icases HK with (#Hr | ⟨HG, HK⟩)
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  ihave HG' := restartPendingGuard_to_pendingGuard γ γ.ph (1 : Qp).half.half $$ HG
  iunfold pendingGuard at HG'
  iunfold applyThreadQ at Hs
  imod writer_pending_rejoin γ s Rw Lk _ writer_pending_mask $$ [$Hi $Hs $HG'] with Hthread
  imod writer_install_reserved c γf γc γb ρ ρ' γc' r Dl Dn D u j hu hj
      $$ [Hl HK Hfloor Hcl Hd Hl' Hc'] with ⟨#Hret, Hnew⟩
  · iframe Hl Hfloor Hcl Hd Hl' Hc' Hnz; iright; iexact HK
  imod Hback $$ [] with Ht
  · iunfold restartPendingKB; ileft; iexact Hret
  imodintro; iframe Ht Hnc Hthread Hret Hnew

end selectedRestartWriter

/-- I-B. Directory-only consumers do not inspect the guard. -/
theorem selectedRestartWriterB_forget [GooseExts] [GooseSemantics] [GooseInterp]
    [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
    {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [raftAsm : go_etcd_io.raft.v3.Assumptions]
    (c : DataNU) (L : GooseLocalGS GF) (γf γb : GName) (r : GName × Ino × Option Nat × GName)
    (γB : BNames) (ρ : GName) (γ : ApplyNames) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    selectedRestartWriterB c γb r γB ρ γ ⊢ runWriterB c L γf γb r γB (some ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro Hc
  iunfold selectedRestartWriterB at Hc
  icases Hc with ⟨%P, %W, %Pk, %Pkh, %Pr, %IC, %Hk, %gic, %gout, Hc⟩
  isimp only [runWriterB]
  iexists P, W, Pk, Pkh, restartPendingGuard γ γ.ph (1 : Qp).half.half, Pr, IC, Hk, gic, gout
  isplitr; · ipureintro; infer_instance
  iExactEq Hc; rfl

/-! ### Part 2: `token γt`-based swap access for `restartPendingGuard` -/

section swapAccessRt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Trade `restartPendingGuard` Arm 1 (`wr ∗ bt ∗ mt`) for Arm 2 (`γ.cur q π`), returning all
three pre-swap shares directly to `SetBackend.specNC`'s AU. -/
theorem writer_restartPending_access_tok (γ : ApplyNames) (s : ApplyState) (π : ApplyPhys)
    (Rw : TRow GF) (Lk : TLink GF) (ρ : GName) (q : Qp)
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (γt : GName) (Hk : Data → IProp GF) (E : CoPset)
    (he : ↑cmtN ⊆ E) (ha : ↑applyN ⊆ E ∖ ↑cmtN) :
    let K := fun Dl Dn => iprop(srvRetired ρ ∨ restartPendingGuard γ π q ∗ KB Dl Dn);
    inv applyN (consInv γ Rw Lk) ∗ applyThread γ s ∗ srvLive ρ ∗
      cmtInvLastR γB P W Pk Pkh Pr K γt Hk ∗ token γt ⊢
      |={E, E ∖ ↑cmtN}=>
        applyThread γ s ∗
        dghostVar π.wr (DFrac.own 1) false ∗
        dghostVar γ.bt (DFrac.own (1 : Qp).half) false ∗
        ghostVar π.mt (1 : Qp).half.half π.m0.1 ∗
        (ghostVar γ.cur q π ={E ∖ ↑cmtN, E}=∗ srvLive ρ ∗ token γt) := by
  intro K
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  iintro ⟨#Hi, Hst, Hl, #Hc, Ht⟩
  imod writer_payload_access_tok γB P W Pk Pkh Pr i0 K γt Hk E he $$ [$Hc $Ht]
    with ⟨%Dl, %Dn, HK, Hback⟩
  unfold K
  icases HK with (#Hr | ⟨HG, HK⟩)
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  iunfold restartPendingGuard at HG
  icases HG with (⟨Hw, Hbt, Hmt⟩ | Hsel)
  · imodintro; iframe Hst Hw Hbt Hmt
    iintro Hsel
    imod Hback $$ [Hsel HK] with Ht
    · iright; iframe HK; iunfold restartPendingGuard; iright; iexists π; iframe Hsel
      ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    imodintro; iframe Hl Ht
  icases Hsel with ⟨%πs, -, Hsel⟩
  imod inv_acc ha $$ Hi with ⟨Hinv, Hclose⟩
  imod Hinv with Hinv
  iunfold applyThread at Hst
  icases Hst with ⟨-, Hcu⟩
  iunfold curOwn at Hcu
  iunfold consInv at Hinv
  icases Hinv with ⟨%πc, %l, %s', %mi, %w, Hcu', -⟩
  icombine Hcu Hcu' as Hfull
  icombine Hfull Hsel gives %hv
  exfalso
  have h2 : (0 : Rat) < q.val := q.2
  have h3 : (1 : Rat) + q.val ≤ 1 := hv.1
  grind

/-- Sync-dir frame law for `restartPendingMd` (matching `bornRestart_syncFrames_sel`). -/
theorem bornRestart_syncFrames_selRt [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
    [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [raftAsm : go_etcd_io.raft.v3.Assumptions]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (γc γb ρ : GName) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys) (q : Qp)
    (gic gout γo : GName) (J : Ino) (A : IProp GF)
    (hfs : ∃ cf, theFs GF = some cf) :
    ⊢ bootSyncLaw (restartPendingMd c γc γb ρ r γ π q gic gout γo)
      (fun y => iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J)))
      (fun y => iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J))) := by
  obtain ⟨⟨S, ok, has, ne⟩, hcf⟩ := hfs
  simp only [bootSyncLaw, restartPendingMd, hcf, onFs_some hcf]
  letI := S; letI := ok; letI := has
  iintro %y ⟨HA, Hn⟩
  imod nameAtFQJ_syncLaw (GF := GF) _ _ _ _ $$ Hn with ⟨%n, Hlb, Hw⟩
  imodintro
  iexists n
  iframe Hlb
  iintro Hc
  iframe HA
  iapply Hw $$ Hc

end swapAccessRt

/-! ### Part 3: Initial open (`bornOpenGlue_selRt`) and first swap (`bornROpen_swap0_rt`) -/

section selOpenAndSwapRt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. Restart-guard atomic open (`md0 = restartPendingMd`): deposits
`dghostVar π0.wr 1 false ∗ dghostVar γ0.bt (1/2) false ∗ ghostVar π0.mt (1/4) π0.m0.1`
into `restartPendingKB`, returning all three on abort and registering `recSlotB ... (some ρ0)`. -/
theorem bornOpenGlue_selRt (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (hs : NamesH) (p : Option Nat) (odb : Option backend.Data) (D : backend.Data)
    (γo γc ρ0 gic gout : GName) (γ0 : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
    (isRestart : Bool) (Q : DA → Unit → IProp GF)
    (hD : odb = some D ∨ (odb = none ∧ D = ∅))
    (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ y,
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
        ghostVar g.γpv (1 : Qp).half (p, some D) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
        ((∃ x, Q x ()) ∨ ⌜isRestart = true ∧ odb ≠ none⌝)) ⊢ Qu y) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) -∗
      ghostVar g.γpv (1 : Qp).half (p, odb) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      srvLive ρ0 -∗
      dghostVar π0.wr (DFrac.own 1) false -∗
      dghostVar γ0.bt (DFrac.own (1 : Qp).half) false -∗
      ghostVar π0.mt (1 : Qp).half.half π0.m0.1 -∗
      tokQ γo -∗ £ 4 -∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) -∗
      □ (⌜odb = none⌝ → dsKB c.γ p D D) -∗
      bornClient L γd g.γb D odb isRestart Q -∗
      dataOpenUpdC (dataBkPath cfg) js hs D
        (restartPendingKB c γc g.γb ρ0 p γ0 π0 (1 : Qp).half.half)
        (kbStageIC c g.γb) (pendingOut ρ0 γc) gic gout γo (gqOf γo) Qu (fun _ => iprop(True)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  let path := dataBkPath cfg
  let pre := iprop(dataStoreB c img eqD L g γd γf WLb ∗
      inv applyN (consInv γ0 TRow.triv Lk) ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) ∗
      ghostVar g.γpv (1 : Qp).half (p, odb) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      srvLive ρ0 ∗ dghostVar π0.wr (DFrac.own 1) false ∗
      dghostVar γ0.bt (DFrac.own (1 : Qp).half) false ∗
      ghostVar π0.mt (1 : Qp).half.half π0.m0.1 ∗
      tokQ γo ∗ £ 4 ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ∗
      □ (⌜odb = none⌝ → dsKB c.γ p D D) ∗
      bornClient L γd g.γb D odb isRestart Q)
  iintro #Hs #HinvA Hv Hpc Hcu0 Hl0 Hwr0 Hbt0 Hmt0 Htok Hlc Hcap #Htie Hau
  ihave Hin : pre $$ [Hv Hpc Hcu0 Hl0 Hwr0 Hbt0 Hmt0 Htok Hlc Hcap Hau]
  · iunfold pre; iframe Hs HinvA Hv Hpc Hcu0 Hl0 Hwr0 Hbt0 Hmt0 Htok Hlc Hcap Htie Hau
  ihave %hfs : ⌜∃ cx, theFs GF = some cx⌝ $$ []
  · iunfold dataStoreB at Hs
    icases Hs with ⟨-, %hp, -⟩
    ipureintro; exact hp.2.1
  obtain ⟨cf, hfs⟩ := hfs
  haveI hne : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h := cf.ne; rw [hS] at h; exact h
  simp only [dataOpenUpdC, onFs_eq]
  iintro %P %W %Pk -
  iapply Fs.osAUnc_coiter _ _ _ pre _ $$ [] Hin
  iintro !> Hin
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold pre at Hin
  icases Hin with ⟨#Hs1, #HinvA1, Hv, Hpc, Hcu0, Hl0, Hwr0, Hbt0, Hmt0, Htok, Hlc, Hcap, #Htie1, Hau⟩
  ihave #Hs' := Hs1
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨#Hinv, -, #Hhand, -⟩
  imod inv_acc (dataBN_sub_openMaskB path) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpc Hpv with %hpv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0, #HB0, %hn⟩
  have hz : d.db = none → n = 0 := fun h => (hn.2.1 h).1
  have hn1 : n = 1 → ¬ bkPreImageU D := by
    intro h1
    obtain ⟨D', hdb', hnb'⟩ := hn.2.2.1 h1
    rcases hD with h | ⟨h, -⟩
    · rw [h] at hdb'; cases hdb'; exact hnb'
    · rw [h] at hdb'; cases hdb'
  ihave #Hnz3 : □ (⌜3 ≤ n⌝ → floorNz γf) $$ []
  · iintro !> %h3
    iapply floorNz_boot γf w0 (hn.2.2.2 (fun hnr => by rcases hn.1 hnr with h | ⟨h, -⟩ <;> omega)) $$ HB0
  icases bornOpen_restFloor c L γf γc d D n hD hz $$ HK Htie1 Hnz3 with ⟨Hds, Hfl⟩
  imod bornClient_open L γd g.γb D d isRestart Q _ (dataMB_sub_openB path) hD
      $$ Hau Hd Hnc with ⟨Hnc, Hstage, Hclient⟩
  ihave %hn0 : ⌜n = 0 → metaIdx D = W64 0⌝ $$ [Hn Hstage]
  · icases Hstage with (%hpre | #Hcl)
    · ipureintro; intro _; exact bkPreImageU_metaIdx hpre.2
    · iunfold bootClosed at Hcl
      ihave %hv := monoNatLbOwn_valid g.γb (1 : Qp).half n 3 $$ Hn Hcl
      ipureintro; intro h0; omega
  icases bornOpen_spine_sel c eqD L g γf WLb d n js hs D γo γc ρ0 hD hz hn0 hn1 $$ Hc Hds with
    ⟨Hdbn, Hfile, #Hcert, Hds, Hsp⟩
  icases bornOpen_payload c g.γb γc d.prov D n $$ Hds Hcert Hstage Hst Hcap with ⟨Hds, HKs, #Hlb⟩
  ihave HK : restartPendingKB c γc g.γb ρ0 d.prov γ0 π0 (1 : Qp).half.half D D $$ [Hwr0 Hbt0 Hmt0 HKs]
  · iunfold restartPendingKB; iright; iframe HKs; iunfold restartPendingGuard; ileft; iframe Hwr0 Hbt0 Hmt0
  imodintro
  isplitl [Hdbn Hfile HK]
  · isplitl [Hdbn]; · iExactEq Hdbn; rfl
    isplitl [Hfile]; · iExactEq Hfile; rfl
    iExactEq HK; rfl
  iframe Hnc
  isplit
  · iintro ⟨Hdbn, Hfile, HK⟩
    icases Hclient with ⟨Hab, -⟩
    imod Hab with ⟨Hau, Hd⟩
    iunfold restartPendingKB at HK
    icases HK with (#Hret | ⟨HG, HKs⟩)
    · iexfalso; iapply srvLive_retired ρ0 $$ [$Hl0 $Hret]
    iunfold restartPendingGuard at HG
    icases HG with (⟨Hwr0, Hbt0, Hmt0⟩ | Hsel)
    rotate_left
    · icases Hsel with ⟨%πs, -, Hsel⟩
      imod inv_acc (openMaskB_applyN path) $$ HinvA1 with ⟨Hia, HcloseA⟩
      imod Hia with Hia
      icases consInv_openQ γ0 (1 : Qp).half Lk $$ [$Hia $Hcu0] with ⟨Ha, Hb, -⟩
      iunfold curOwn at Hb
      ihave Hfull := (ghostVar_split_half γ0.cur 1 γ0.ph).2 $$ [$Ha $Hb]
      icombine Hfull Hsel gives %hv
      exfalso; exact Qp_one_add_not_le _ hv.1
    icases Hsp with ⟨Hback, -⟩
    ihave Hc := Hback $$ [Hdbn] [Hfile]
    · iExactEq Hdbn; rfl
    · iExactEq Hfile; rfl
    icases Hfl with ⟨Hback, -⟩
    ihave Hf := Hback $$ Hds
    icases bornOpen_abort c g.γb γc d.prov D n $$ Hn HKs with ⟨Hn, Hst, Hcap⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hc Hf Hst] with -
    · inext; ileft
      iunfold dataRepB
      iexists d
      iframe Hd Hl1 Hl2 Hpv Hrow
      iexists n
      iframe Hn Hpf
      iexists (BornPh.rest (some (js, hs, hs)) none)
      iframe Hv' Htr
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
      iframe Hc Hf Hst
      iexists w0; iframe HB0; ipureintro; exact hn
    imodintro
    try simp only
    iunfold pre
    iframe Hs1 HinvA1 Hv Hpc Hcu0 Hl0 Hwr0 Hbt0 Hmt0 Htok Hlc Hcap Htie1 Hau
  · iintro %y ⟨%hcr, #Hrec, Hout⟩
    icases Hclient with ⟨-, Hcommit⟩
    imod Hcommit with ⟨Hd, HQ⟩
    icases Hfl with ⟨-, Hcommit⟩
    imod Hcommit $$ Hlb with ⟨Hfr, #Hfl, #Hfz⟩
    icases (lc_split (n := 1) (m := 3)).1 $$ Hlc with ⟨Hlc, Hrest⟩
    icases (lc_split (n := 1) (m := 2)).1 $$ Hrest with ⟨H1, Hrest⟩
    icases (lc_split (n := 1) (m := 1)).1 $$ Hrest with ⟨H2, H3⟩
    imod bornOpen_slot c img L g γf WLb y.2 d.prov D γo γc (some ρ0) path $$ Hhand Hlc [] with #Hpo
    · isimp only [recSlotB]
      iexists restartPendingGuard γ0 π0 (1 : Qp).half.half, kbStageIC c g.γb, pendingOut ρ0 γc, gic, gout, P, W, Pk,
        kbStageB c γc g.γb d.prov
      isplitr; · ipureintro; intro _ _; exact .rfl
      iExactEq Hrec; rfl
    icases Hsp with ⟨-, Hcommit⟩
    ihave Hb := Hcommit $$ %y.1 %y.2 %hcr Hout Hl0 Hpo Htok H1 H2 H3 Hfl Hfz Hfr
    imod ghostVar_update_halves (BornPh.ropen js γo γc d.db (some ρ0)) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imod ghostVar_update_halves (d.prov, some D) g.γpv _ _ $$ Hpc Hpv with ⟨Hpc, Hpv⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hb] with -
    · inext; ileft
      iunfold dataRepB
      iexists {d with db := some D}
      iframe Hd
      isplitl [Hl1]; · iexact Hl1
      isplitl [Hl2]; · iexact Hl2
      isplitl [Hpv]; · iexact Hpv
      isplitl [Hrow]; · iExactEq Hrow; rfl
      iexists n
      iframe Hn Hpf
      iexists (BornPh.ropen js γo γc d.db (some ρ0))
      isimp only [bornModeB, BornPh.mode]
      iframe Hv' Hb
      iExactEq Htr; rfl
    imodintro
    iapply hQu y
    iframe Hv Hpc Hcu0 HQ

/-- I-B, I-L. **First `SetBackend.specNC` swap AU (`SwapAu0`)** for `restartPendingMd`:
returns `applyThread γ0 s0 ∗ dghostVar π0.wr 1 false ∗ dghostVar γ0.bt (1/2) false ∗
ghostVar π0.mt (1/4) π0.m0.1`, ready for `wp_ci_swapBoot_au` to recombine `bootTok γ0`
and `ghostVar π0.mt (1/2) π0.m0.1`. -/
theorem bornROpen_swap0_rt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (γo γc ρ0 gic gout : GName) (r : Option Nat) (odb : Option backend.Data)
    (γ0 : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF) (s0 : ApplyState)
    (path : GoString) (γB : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (io : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := restartPendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo;
    let Qo := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ R y);
    let QoOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      openOutM path γB P W Pk noFsync Qo io md Pr Hk -∗
      ghostVar γ0.st (1 : Qp).half s0 -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γ0 s0 ∗
        dghostVar π0.wr (DFrac.own 1) false ∗
        dghostVar γ0.bt (DFrac.own (1 : Qp).half) false ∗
        ghostVar π0.mt (1 : Qp).half.half π0.m0.1 ∗
        (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutM path γB P W Pk noFsync QoOut io md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md Qo QoOut
  iintro #Hs #HinvA Hout Hs0 Hnc
  iunfold openOutM at Hout
  isimp only [md, restartPendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, Hcu0, HR⟩, Hdir⟩
  ihave Hst : applyThread γ0 s0 $$ [Hs0 Hcu0]
  · iunfold applyThread; iunfold curOwn; iframe Hs0 Hcu0
  iunfold dataStoreB at Hs
  icases Hs with ⟨#HinvD, -, -⟩
  have hM := setBackend_masks
  imod inv_acc hM.1 $$ HinvD with ⟨Hi, HcloseD⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hi] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1, #Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R0, %jd, %jm, %js0, %i0, %hd, %hm, %hs, %D, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hpo, Htok,
    Hc1, Hc2, Hc3, #Hfl, #Hfl3, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, hn0, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  isimp only [ropenPinB] at Hpo
  icases Hpo with ⟨Hl0, #Hpin0⟩
  ihave #Hcmt0 := Hcmt
  iunfold cmtInvKc at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  ihave #Hlast' : cmtInvLastR γB P (W γB) (Pk γB) (Pk γB) (Pr γB)
      (fun Dl Dn => iprop(srvRetired ρ0 ∨ restartPendingGuard γ0 (futPhys π0 γB) (1 : Qp).half.half ∗ kbStageB c γc g.γb r Dl Dn))
      γo (Hk γB) $$ []
  · iExactEq Hlast; rfl
  iunfold tokQ at Htok
  icases Htok with ⟨Htok, HgqT⟩
  imod writer_restartPending_access_tok γ0 s0 (futPhys π0 γB) TRow.triv Lk ρ0 (1 : Qp).half.half
      γB P (W γB) (Pk γB) (Pk γB) (Pr γB) io (kbStageB c γc g.γb r) γo (Hk γB)
      ((⊤ \ ↑ciN) \ ↑dataBN) hM.2.1 hM.2.2 $$ [$HinvA $Hst $Hl0 $Hlast' $Htok]
    with ⟨Hst, Hwr0, Hbt0, Hmt0, HcloseC⟩
  imodintro
  iframe Hnc Hst Hwr0 Hbt0 Hmt0
  iintro Hcu4
  imod HcloseC $$ Hcu4 with ⟨Hl0, Htok⟩
  ihave Htok : tokQ _ $$ [Htok HgqT]
  · iunfold tokQ; iframe Htok HgqT
  imod HcloseD $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Htm Hsc Hdbn Hl0 Htok Hc1 Hc2 Hc3 Hraw Hfr Hroot] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.ropen js γo γc odb (some ρ0))
    iframe Hv' Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    isplitr; · ipureintro; exact hpr
    iexists R0, jd, jm, js, i0, hd, hm, hs, D, M, E, γo, γc, nl
    isplitr; · ipureintro; exact ⟨hR, hown, hpend, hdb, hi0, hmap, rfl, rfl, rfl, hn0, hn1⟩
    iframe HpR Hpins Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Htok Hc1 Hc2 Hc3 Hfl Hfl3 Hraw Hfr Hroot
    isimp only [ropenPinB]; iframe Hl0 Hpin0
  imodintro
  iunfold openOutM
  dsimp only [md, restartPendingMd]
  iframe Hcmt0 Hdir
  iexists oc
  dsimp only [QoOut]
  iframe Hv HR

/-- I-B, I-L. Distinct-`Pkh` (`openOutMH`) twin of `bornROpen_swap0_rt`. -/
theorem bornROpen_swap0_rtH (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (γo γc ρ0 gic gout : GName) (r : Option Nat) (odb : Option backend.Data)
    (γ0 : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF) (s0 : ApplyState)
    (path : GoString) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (io : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := restartPendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo;
    let Qo := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ R y);
    let QoOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      openOutMH path γB P W Pk Pkh noFsync Qo io md Pr Hk -∗
      ghostVar γ0.st (1 : Qp).half s0 -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γ0 s0 ∗
        dghostVar π0.wr (DFrac.own 1) false ∗
        dghostVar γ0.bt (DFrac.own (1 : Qp).half) false ∗
        ghostVar π0.mt (1 : Qp).half.half π0.m0.1 ∗
        (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutMH path γB P W Pk Pkh noFsync QoOut io md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md Qo QoOut
  iintro #Hs #HinvA Hout Hs0 Hnc
  iunfold openOutMH at Hout
  isimp only [md, restartPendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, Hcu0, HR⟩, Hdir⟩
  ihave Hst : applyThread γ0 s0 $$ [Hs0 Hcu0]
  · iunfold applyThread; iunfold curOwn; iframe Hs0 Hcu0
  iunfold dataStoreB at Hs
  icases Hs with ⟨#HinvD, -, -⟩
  have hM := setBackend_masks
  imod inv_acc hM.1 $$ HinvD with ⟨Hi, HcloseD⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hi] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1, #Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R0, %jd, %jm, %js0, %i0, %hd, %hm, %hs, %D, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hpo, Htok,
    Hc1, Hc2, Hc3, #Hfl, #Hfl3, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, hn0, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  isimp only [ropenPinB] at Hpo
  icases Hpo with ⟨Hl0, #Hpin0⟩
  ihave #Hcmt0 := Hcmt
  iunfold cmtInvKcH at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  ihave #Hlast' : cmtInvLastR γB P (W γB) (Pk γB) (Pkh γB) (Pr γB)
      (fun Dl Dn => iprop(srvRetired ρ0 ∨ restartPendingGuard γ0 (futPhys π0 γB) (1 : Qp).half.half ∗ kbStageB c γc g.γb r Dl Dn))
      γo (Hk γB) $$ []
  · iExactEq Hlast; rfl
  iunfold tokQ at Htok
  icases Htok with ⟨Htok, HgqT⟩
  imod writer_restartPending_access_tok γ0 s0 (futPhys π0 γB) TRow.triv Lk ρ0 (1 : Qp).half.half
      γB P (W γB) (Pk γB) (Pkh γB) (Pr γB) io (kbStageB c γc g.γb r) γo (Hk γB)
      ((⊤ \ ↑ciN) \ ↑dataBN) hM.2.1 hM.2.2 $$ [$HinvA $Hst $Hl0 $Hlast' $Htok]
    with ⟨Hst, Hwr0, Hbt0, Hmt0, HcloseC⟩
  imodintro
  iframe Hnc Hst Hwr0 Hbt0 Hmt0
  iintro Hcu4
  imod HcloseC $$ Hcu4 with ⟨Hl0, Htok⟩
  ihave Htok : tokQ _ $$ [Htok HgqT]
  · iunfold tokQ; iframe Htok HgqT
  imod HcloseD $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Htm Hsc Hdbn Hl0 Htok Hc1 Hc2 Hc3 Hraw Hfr Hroot] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.ropen js γo γc odb (some ρ0))
    iframe Hv' Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    isplitr; · ipureintro; exact hpr
    iexists R0, jd, jm, js, i0, hd, hm, hs, D, M, E, γo, γc, nl
    isplitr; · ipureintro; exact ⟨hR, hown, hpend, hdb, hi0, hmap, rfl, rfl, rfl, hn0, hn1⟩
    iframe HpR Hpins Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Htok Hc1 Hc2 Hc3 Hfl Hfl3 Hraw Hfr Hroot
    isimp only [ropenPinB]; iframe Hl0 Hpin0
  imodintro
  iunfold openOutMH
  dsimp only [md, restartPendingMd]
  iframe Hcmt0 Hdir
  iexists oc
  dsimp only [QoOut]
  iframe Hv HR

end selOpenAndSwapRt

/-! ### Part 4: Recovery install (`bornInstall_open_selRt`, `bornRestartRec_bundle_selRt`) and `SwapAu1` (`bornRun_swap1_rt`) -/

section selRecoveryRt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem selRt_quarter_add_quarter : Qp.quarter + Qp.quarter = (1 : Qp).half :=
  Subtype.ext (by simp only [Qp.val_add, Qp.val_quarter, Qp.val_half, Qp.val_one]; grind)

/-- I-B, I-S, I-L. Atomic recovery open for `restartPendingMd` retiring `ρ0` (from `restartPendingKB`)
and installing `ρ1` with `restartPendingGuard γA πJ (1/4)`. -/
theorem bornInstall_open_selRt [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (γA : ApplyNames) (πJ : ApplyPhys) (M : IProp GF) (Z : Ino → IProp GF)
    (γo γc ρ0 : GName) (r0 : Option Nat) (i0 : Ino) (u : Nat)
    (γoB : BNames) (P0 : BParams) (W0 Pk0 Pkh0 : IProp GF)
    (Pr0 : GMap GoString BktData → IProp GF) (Hk0 : Data → IProp GF)
    (γo' γc' ρ1 gic' gout' : GName) (j : w64) (Dj : Data) (is J : Ino)
    (hlive : Robust.dbLive Dj) (hu : u < uint.nat j) (hg : gnAtB g γf)
    (P : BParams) (W Pk : BNames → IProp GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let Out' : Data → IProp GF := pendingOut ρ1 γc';
    let bm := restartPendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo';
    let Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(⌜y.1 = none⌝ ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
        M ∗
        onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
          osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h)));
    let Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
        Z y.2);
    let E := ((((⊤ : CoPset) ∖ ↑(dbNs (config.backendPathOf c.dd))) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN;
    let finish := iprop(srvRetired ρ0 -∗ restartPendingGuard γA γA.ph (1 : Qp).half.half -∗
      monoNatLbOwn γf (uint.nat j) -∗
      □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k) ={E}=∗ M);
    let Qr : Fs.Ino → IProp GF := fun _ =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0)) ∗
        bornInstallReceipt c L γd j);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      finish -∗ (∀ i : Ino, M -∗ onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i J) -∗ Z i) -∗
      cmtInvLastR γoB P0 W0 Pk0 Pkh0 Pr0 (restartPendingKB c γc g.γb ρ0 r0 γA γA.ph (1 : Qp).half.half) γo Hk0 -∗
      srvLive ρ1 -∗ restartPendingGuard γA πJ (1 : Qp).half.half -∗
      ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗
      □ (⌜0 < uint.nat j⌝ → floorNz γf) -∗
      (∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J) -∗
      tokQ γo' -∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) -∗
      savedPredOwn gic' DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout' DFrac.discard Out' -∗
      £ 1 -∗ £ 1 -∗
      fileAtID (config.backendPathOf c.dd) srvRowShare is J Qr -∗
      newFileM (config.backendPathOf c.dd) false Dj Qu Qc P W Pk bm := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro Out' bm Qu Qc E finish Qr
  iintro #Hs #HclB Hfinish Hpack #Hlast0 Hl1 HG1 #Hlit #Hi #Hfnz
    ⟨%R0, #HpR0, %hok0, #HR0, #Hpath0⟩ Htok' Hcap' #Hgic' #Hgout' Hlc1 Hlc2 Hfid
  ihave #HimgJ : srvImageM c.γ j Dj $$ []
  · rw [← hImg]; iexact Hi
  icases recv_image_lb c.γ j Dj $$ HimgJ with ⟨%Cj, #HclCj, %hCj⟩
  have hj_meta : uint.nat (metaIdx Dj) = uint.nat j := congrArg uint.nat hCj.2
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, #Hhand, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  have hpath_eq : config.backendPathOf c.dd = child (config.snapDirOf c.dd) go!"db" := rfl
  iunfold fileAtID at Hfid
  isimp only [onFs_eq] at Hfid
  icases Hfid with ⟨Hnf, Hv, #Hrec⟩
  iunfold nameAtFQJD at Hnf
  icases Hnf with ⟨%R1, %d1, %b1, %dq1, %qc1, %h, %hp1, #Hos, #Hsh1, Hps1, Hcp1, Hnm1, #Hdur⟩
  obtain ⟨hp_ch, hnb1, hcur1, hfits1⟩ := hp1
  have hdb_ok : NameOk go!"db" := by unfold NameOk; decide
  obtain ⟨hd1, hb1⟩ := snapCrash.child_inj hdb_ok hnb1 (hpath_eq.symm.trans hp_ch)
  subst d1; subst b1
  have hcp_sp := osCallPerm_split (L := atCtxD L) (callKey R1 (config.snapDirOf c.dd)) qc1.half qc1.half
  rw [Qp.half_add_half] at hcp_sp
  icases hcp_sp.1 $$ Hcp1 with ⟨HcpA, HcpB⟩
  icases osPathS_dfracHalf (L := atCtxD L) R1 (config.snapDirOf c.dd) dq1 J $$ Hps1 with ⟨HpsA, HpsB⟩
  have hnm_sp := osNames_frac (L := atCtxD L) J (.only [go!"db"]) Qp.quarter Qp.quarter h
  rw [selRt_quarter_add_quarter] at hnm_sp
  isimp only [srvRowShare] at Hnm1
  icases hnm_sp.1 $$ Hnm1 with ⟨HnqA, HnqB⟩
  iunfold newFileM
  dsimp only [bm, restartPendingMd]
  isplitr; · ipureintro; rfl
  isplitr [Hgic' Hgout']
  rotate_left
  · iframe Hgic' Hgout'
    ihave #Hlaws := writer_restartPending_laws c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half
    iExactEq Hlaws; rfl
  isimp only [onFs_eq]
  iexists J, go!"db", .only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  isplitr
  · ipureintro
    refine ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun Jx hJx => by simp [hcur1] at hJx⟩
  isplitl [HpsA HcpA]
  · iunfold nameDirF
    iexists R1, config.snapDirOf c.dd, dfracHalf dq1, qc1.half
    iframe Hos Hsh1 HpsA HcpA
    ipureintro; exact ⟨hpath_eq, hdb_ok, hfits1⟩
  isplitl [HnqA]
  · dsimp only [osCrOwn]; iexact HnqA
  isplitr [HpsB HcpB Hpack]
  rotate_left
  · iintro %x %oc %hcr ⟨%hx1, Hv', HM, Hnq2⟩ HcrO
    isimp only [onFs_eq] at Hnq2
    icases Hnq2 with ⟨%h2, %hcur2, Hnq2⟩
    rcases oc with _ | ⟨y, s, i'⟩
    · isimp only [osCrOutO, crOut] at HcrO
      have ex2 : x.2 = is := by
        simp only [crIno, hcur1, Option.some.injEq, Fs.Node.file.injEq] at hcr
        exact hcr.symm
      subst ex2
      ihave %eh := osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ h h2 $$ HcrO Hnq2
      subst h2
      ihave Hnm_full : osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own srvRowShare) h $$ [HcrO Hnq2]
      · isimp only [srvRowShare]; iapply hnm_sp.2; iframe HcrO Hnq2
      dsimp only [Qc]
      iframe Hv'
      iapply Hpack $$ %x.2 HM
      isimp only [onFs_eq]
      iunfold nameAtFQJ
      iexists R1, config.snapDirOf c.dd, go!"db", dfracHalf dq1, qc1.half, h
      iframe Hos Hsh1 HpsB HcpB Hnm_full
      ipureintro; exact ⟨hpath_eq, hdb_ok, hcur1, hfits1⟩
    · isimp only [osCrOutO, crOut] at HcrO
      icases HcrO with ⟨%hnone, -, -⟩
      exfalso
      have h1 := hnone.1
      rw [hcur1] at h1
      cases h1
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0)) ∗
    finish ∗ srvLive ρ1 ∗ restartPendingGuard γA πJ (1 : Qp).half.half ∗
    tokQ γo' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) ∗ £ 1 ∗ £ 1) _
    $$ [] [HnqB Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2]
  rotate_left
  · iframe HnqB Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2
  iintro !> ⟨HnqB, Hv, Hfinish, Hl1, HG1, Htok', Hcap', Hlc1, Hlc2⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc (dataBN_sub_openMaskB (config.backendPathOf c.dd)) $$ Hinv with ⟨Hi', Hclose⟩
  imod Hi' with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1d, #Hl2d, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  icases Htr with ⟨Htr, Hmark⟩
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R2, %jd, %jm, %js2, %i02, %hd2, %hm2, %hs2, %γt2, %γk, %γl, %γh, %γc2, %nl2,
    %hf2, #HpR2, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl2, Hpk, #Hps, Htok0, Htk,
    Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, Hpv2⟩, #Hsn, #Hfl0⟩
  obtain ⟨hrd2, hown2, hcl2, hcur2, hrtup2, hne1⟩ := hf2
  obtain ⟨eγt, er0, eγc⟩ : γo = γt2 ∧ r0 = d.prov ∧ γc = γc2 := by
    simpa only [Prod.mk.injEq, runOpenedB, true_and] using hrtup2
  subst eγt; subst er0; subst eγc
  ihave %eR2 := dataPin_agreeB g.γR R2 R0 $$ HpR2 HpR0
  subst R2
  ihave %hJ_eq : ⌜J = js2 ∧ J = J⌝ $$ []
  · iapply bornInstall_directory c L R0 jd js2 J J hok0 hrd2
    iframe HR0 Hpath0 H3
  have eJ : J = js2 := hJ_eq.1
  subst js2
  isimp only [runFileB] at Hpk
  icases Hpk with ⟨Hl0, Hslot0⟩
  isimp only [runTokenB] at Htok0
  imod bornInstall_openCommit c L g γd γf γc ρ0 ρ1 γc' WLb hW R0 j J i02 is hs2 h d Dj
      hlive hpr.2.1 hpr.2.2.2 hcur1 γoB P0 W0 Pk0 Pkh0 Pr0 γo Hk0
      (restartPendingGuard γA γA.ph (1 : Qp).half.half) (restartPendingGuard γA πJ (1 : Qp).half.half)
      u hu (config.backendPathOf c.dd)
      $$ Hrec HimgJ Hlit Hdur [] HclB Hfnz [Hd Hpv Hpv2 Hdbn HnqB Htok0 Hl0 Hfr Hl1 Hcap' HG1 Htr Hrow] Hnc
      with ⟨Hnames, Hfile, HK1, Hnc, Hcommit⟩
  · iExactEq Hlast0; rfl
  · dsimp only
    iframe Hd Hpv Hpv2 Hdbn HnqB Htok0 Hl0 Hfr Hl1 Hcap' HG1 Htr Hrow
  imodintro
  isimp only at Hnames
  iframe Hnames Hfile Hnc
  isplitl [HK1]
  · iExactEq HK1; rfl
  isplit
  · iintro ⟨Hnames, Hfile, HK1⟩
    icases Hcommit with ⟨Hab, -⟩
    imod Hab $$ Hnames Hfile [HK1] with
      ⟨⟨Hd, Hpv, Hpv2⟩, Hdbn, HnqB, Htok0, ⟨Hl0, Hfr, Hl1, Hcap', HG1⟩, Htr, Hrow⟩
    · iExactEq HK1; rfl
    imod Hclose $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hmark Hcd Htd Hcm Hmr Hsc Hdbn Hl0 Hslot0 Htok0 Htk
        Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2] with -
    · inext; ileft
      iunfold dataRepB
      iexists d
      iframe Hd Hl1d Hl2d Hpv Hrow
      iexists n
      iframe Hn Hpf
      iexists (BornPh.running (some j) none u (γo, i0, d.prov, γc) true (some ρ0))
      iframe Hv'
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
      iframe Htr Hmark Hsn Hfl0
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, J, i02, hd2, hm2, hs2, γo, γk, γl, γh, γc, nl2
      isimp only [runTokenB]
      iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl2 Hps Htok0 Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl2, hcur2, rfl, hne1⟩
      isimp only [runFileB]; iframe Hl0 Hslot0
    imodintro
    isimp only at HnqB
    isplitl [HnqB]; · iExactEq HnqB; rfl
    iframe Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2
  · iintro %y ⟨%hcr, #Hrec1, Hout⟩
    icases Hcommit with ⟨-, Hco⟩
    imod Hco $$ %y.1 %y.2 %hcr Hout with
      ⟨⟨%hy1, %hy2⟩, ⟨Hd, Hpv, Hpv2⟩, Hhalf, Hq, -, #Hret, HG0, Hl1, Hfr', Htr', Hrow', #Hlp', #Hfl1, #Hrm⟩
    have ey2 : y.2 = is := hy2
    subst ey2
    isimp only at Hhalf Hq
    imod Hfinish $$ Hret HG0 Hfl1 Hrm with HM
    imod bornOpen_livePin c img L g γf WLb y.2 (some (uint.nat j)) Dj γo' γc' ρ1
        (restartPendingGuard γA πJ (1 : Qp).half.half) (kbStageIC c g.γb) Out' gic' gout'
        (config.backendPathOf c.dd) P W Pk $$ Hhand Hlc1 Hlc2 Hl1 [] with Hpin'
    · iExactEq Hrec1; rfl
    icases runFileB_init g γo' y.2 (some (uint.nat j)) γc' ρ1 $$ [$Hpin' $Htok'] with ⟨Hpin', Htok'⟩
    imod ghostVar_update_halves
        (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) g.γv _ _
      $$ Hv Hv' with ⟨Hv, Hv'⟩
    iunfold nameCrash at Hdur
    icases Hdur with ⟨%nl1, #Hcl1, %hcl1⟩
    imod Hclose $$ [Hd Hpv Hrow' Hn Hpf Hv' Htr' Hmark Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk
        Hc1 Hc2 Hc3 Hfr' Hroot Hpv2] with -
    · inext; ileft
      iunfold dataRepB
      iexists (daRenDone (uint.nat j) Dj d)
      iframe Hd Hpv Hrow'
      isplitr; · simp only [daRenDone, optLb]; ipureintro; trivial
      isplitr
      · simp only [daRenDone]
        iapply optLb_orInl WLb iprop(False) (some (uint.nat j)) $$ Hlp'
      iexists n
      iframe Hn Hpf
      iexists (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1))
      iframe Hv'
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
      iframe Htr' Hmark
      isplitr; · ipureintro; exact ⟨rfl, rfl, (fun _ h => by cases h), rfl⟩
      isplitl [Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2]
      · iexists R0, jd, jm, J, y.2, hd2, hm2, h, γo', γk, γl, γh, γc', nl1
        isimp only [daRenDone, runDbB, runLendB, lendBB]
        iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Hps Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2
        isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl1, hcur1, rfl, hne1⟩
        iunfold commitLbOr; iright; iexact Hcl1
      isplitr
      · simp only [daRenDone]
        cases hj' : d.snaps !! uint.nat j with
        | none =>
          have he : GMap.delete (uint.nat j) d.snaps = d.snaps := by
            apply GMap.ext_iff'.2
            intro t
            by_cases ht : t = uint.nat j
            · subst t; rw [GMap.lookup_delete, hj']
            · rw [GMap.lookup_delete_ne _ (Ne.symm ht)]
          rw [he]; iexact Hsn
        | some Dold =>
          icases (BigSepM.bigSepM_delete (Φ := fun t D => iprop(∃ (k : w64) (V : backend.Data),
            ⌜uint.nat k = t ∧ ∀ D0, eqD D0 V → eqD D0 D⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V)) hj').1 $$ Hsn with ⟨-, Hrest⟩
          iexact Hrest
      · iintro !> %D1 %hD1
        simp only [daRenDone] at hD1
        cases hD1
        rw [hj_meta]; iexact Hfl1
    imodintro
    dsimp only [Qu]
    iframe Hv HM
    isplitr; · ipureintro; exact hy1
    isimp only [onFs_eq]
    iexists h
    iframe Hq
    ipureintro; exact hcur1

/-- I-B, I-S, I-F, I-L. Complete restart-guard `bkRecPartsQ` recovery bundle: retires `ρ0` (returning
`#Hret : srvRetired ρ0` in `Qc` so callers can also retire `ρ0`'s pre-pub/lend invariants) and
installs `ρ1` with `restartPendingMd` carrying `dghostVar πJ.wr 1 false ∗ dghostVar γA.bt (1/2) false ∗
ghostVar πJ.mt (1/4) πJ.m0.1`. -/
theorem bornRestartRec_bundle_selRt [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (hdd : c.dd = cfg.DataDir') (hnf : cfg.UnsafeNoFsync' = false) (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF)
    (γo γc ρ0 : GName) (r0 : Option Nat) (i0 js js' isrc : Ino) (u : Nat)
    (γoB : BNames) (P0 : BParams) (W0 Pk0 Pkh0 : IProp GF)
    (Pr0 : GMap GoString BktData → IProp GF) (Hk0 : Data → IProp GF)
    (γo' γc' ρ1 gic' gout' : GName) (j : w64) (Dj : Data)
    (hlive : Robust.dbLive Dj) (hu : u < uint.nat j) (hg : gnAtB g γf) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let Out' : Data → IProp GF := pendingOut ρ1 γc';
    let bm : Fs.Ino → BModeF HasLC.hasLC GF := fun _ =>
      restartPendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo';
    let Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(⌜y.1 = none⌝ ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
        (ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
        ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
        monoNatLbOwn γf (uint.nat j) ∗ srvRetired ρ0) ∗
        onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
          osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)));
    let Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
        ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
        ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
        monoNatLbOwn γf (uint.nat j) ∗
        srvRetired ρ0 ∗
        snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        □ WLb (uint.nat j) ∗
        (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')));
    let Qr : Fs.Ino → IProp GF := fun _ =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0)) ∗
        bornInstallReceipt c L γd j);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph -∗
      srvLive ρ1 -∗
      dghostVar πJ.wr (DFrac.own 1) false -∗
      dghostVar γA.bt (DFrac.own (1 : Qp).half) false -∗
      ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) false (some ρ0)) -∗
      bornMember c L γd -∗
      cmtInvLastR γoB P0 W0 Pk0 Pkh0 Pr0 (restartPendingKB c γc g.γb ρ0 r0 γA γA.ph (1 : Qp).half.half) γo Hk0 -∗
      bPathQ γoB.db (config.backendPathOf cfg.DataDir') srvRowShare js -∗
      imgPinB g j Dj -∗ ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗
      snapSaved c.γsd j -∗ dbCertS c.γ (some (uint.nat j)) Dj -∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      □ WLb (uint.nat j) -∗
      floorNz γf -∗
      tokQ γo' -∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) -∗
      monoNatLbOwn γc' (uint.nat (metaIdx Dj)) -∗
      savedPredOwn gic' DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout' DFrac.discard Out' -∗
      £ 1 -∗ £ 1 ={⊤}=∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        bkRecPartsQ cfg j Dj γoB (some i0) (some (1 : Qp).half) js' (fun i' => iprop(⌜i' = isrc⌝))
          srvRowShare (some (1 : Qp).half) bm Qu Qc Qr P W Pk := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro Out' bm Qu Qc Qr
  iintro #Hs #HclB #HinvA Hcu8 Hl1 HwrJ HbtJ HmtJ Hv #Hmem #Hlast0 Hbp #Hpin #Hlit #Hi #Hsv #HcertJ #Hdir #Hw0 #Hfnz
    Htok' Hcap' #HcapLb' #Hgic' #Hgout' Hlc1 Hlc2
  imod bornTake_directory c img eqD L γd γf WLb g γoB js $$ [Hbp] with ⟨Hbp, %R0, #HpR0, %hok0, #HR0, #Hpath0⟩
  · iframe Hs; rw [hdd]; iexact Hbp
  imodintro
  iintro %P %W %Pk
  iunfold bkRecPartsQ
  iexists js
  isplitl [Hbp]
  · rw [← hdd]; iexact Hbp
  isplitl [Hv]
  · iintro %D0' - - -
    have hdst : config.backendPathOf c.dd = child (config.snapDirOf c.dd) go!"db" := rfl
    ihave Hren := bornRestartRec_renStep_sel c img eqD L g γd γf WLb j js i0 u (γo, i0, r0, γc) ρ0 Dj γoB
        (fun i' => iprop(⌜i' = isrc⌝)) (config.snapDirOf c.dd) hdst hlive hg hu hImg
      $$ Hs Hv Hmem Hpin Hlit Hi Hsv HcertJ Hw0 []
    · iexists R0; iframe HpR0 HR0 Hpath0; ipureintro; exact hok0
    iunfold renStep at Hren
    iunfold renStep
    icases Hren with (%hnone | Hren)
    · ileft; ipureintro; exact hnone
    iright
    iunfold dataStoreB at Hs
    icases Hs with ⟨-, %hsto, -⟩
    obtain ⟨cf, hfs⟩ := hsto.2.1
    haveI : FsNoErrAll := by
      have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
        cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
      have h1 := cf.ne; rw [hS] at h1; exact h1
    isimp only [onFs_eq, hdd, srvRowShare] at Hren
    isimp only [onFs_eq, hdd, srvRowShare]
    iintro %R %d %bs %bt %i %old %h %hd %l1 %l2 %hp Hsrc Hdst HF
    ihave Hau := Hren $$ %R %d %bs %bt %i %old %h %hd %l1 %l2 %hp Hsrc Hdst HF
    iapply osAUnc_coiter (L := atCtxD L) _ _ _ _ _ $$ [] Hau
    iintro !> Hau
    ihave Hp := osAUnc_unfold (L := atCtxD L) _ _ _ _ $$ Hau
    unfold osAUncPre
    iintro Hnc
    imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
    imodintro
    iframe Hα Hnc
    isplit
    · icases Hcl with ⟨Hab, -⟩; iexact Hab
    · icases Hcl with ⟨-, Hco⟩
      iintro %o Ho
      imod Hco $$ %o Ho with ⟨Hout, Hq⟩
      imodintro
      isplitl [Hout]; · iExactEq Hout; rfl
      iintro %ho
      icases Hq $$ %ho with ⟨Hv', #Hrec, -⟩
      dsimp only [Qr]
      iframe Hv' Hrec
  · iintro %is Hfid -
    let M := iprop(ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗ monoNatLbOwn γf (uint.nat j) ∗ srvRetired ρ0)
    let Z := fun i : Ino => iprop(ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗ monoNatLbOwn γf (uint.nat j) ∗
      srvRetired ρ0 ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗ □ WLb (uint.nat j) ∗
      ∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i J'))
    isimp only [← hdd] at Hfid
    simp only [Qc, ← hdd, hnf]
    iapply bornInstall_open_selRt c img eqD L g γd γf WLb hW hImg γA πJ M Z
        γo γc ρ0 r0 i0 u γoB P0 W0 Pk0 Pkh0 Pr0 Hk0 γo' γc' ρ1 gic' gout' j Dj is js hlive hu hg P W Pk
      $$ Hs HclB [Hcu8] [] Hlast0 Hl1 [HwrJ HbtJ HmtJ] Hlit Hi [] [] Htok' Hcap' Hgic' Hgout' Hlc1 Hlc2 Hfid
    · iintro #Hret HG #Hfl -
      iunfold restartPendingGuard at HG
      icases HG with (⟨Hwr, -, -⟩ | Hsel)
      · imod writer_pending_current_false γA TRow.triv Lk (1 : Qp).half.half.half _
          (openMaskB_applyN (config.backendPathOf c.dd)) $$ [$HinvA $Hcu8 $Hwr] with Hfalse
        iexfalso; iexact Hfalse
      icases Hsel with ⟨%πs, -, Hcu4⟩
      icombine Hcu8 Hcu4 gives %heq
      obtain ⟨-, hπs⟩ := heq
      subst πs
      imodintro; dsimp only [M]; iframe Hcu8 Hcu4 Hfl Hret
    · iintro %i ⟨H8, H4, #Hfl, #Hret⟩ Hname
      dsimp only [Z]; iframe H8 H4 Hfl Hret Hdir Hw0; iexists js; iexact Hname
    · iunfold restartPendingGuard; ileft; iframe HwrJ HbtJ HmtJ
    · iintro !> -; iexact Hfnz
    · iexists R0; iframe HpR0 HR0 Hpath0; ipureintro; exact hok0

/-- I-L, I-B, I-S. `bornRun_swap` twin for `restartPendingMd`: trades `restartPendingGuard` Arm 1
(`wr ∗ bt ∗ mt`) for Arm 2 (`γA.cur (1/4) (futPhys πJ γB2)`). -/
theorem bornRun_swap_rt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (γo' γc' ρ1 gic' gout' : GName) (r' : Option Nat)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF) (s : ApplyState)
    (path : GoString) (γB2 : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i1 : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := restartPendingMd c γc' g.γb ρ1 r' γA πJ (1 : Qp).half.half gic' gout' γo';
    let QcJOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      openOutM path γB2 P W Pk noFsync QcJOut i1 md Pr Hk -∗
      applyThread γA s -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γA s ∗
        dghostVar πJ.wr (DFrac.own 1) false ∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
        ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 ∗
        (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutM path γB2 P W Pk noFsync QcJOut i1 md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md QcJOut
  iintro #Hs #HinvA Hout Hst Hnc
  iunfold openOutM at Hout
  isimp only [md, restartPendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, HR⟩, Hdir⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨#HinvD, -, -⟩
  have hM := setBackend_masks
  imod inv_acc hM.1 $$ HinvD with ⟨Hi, HcloseD⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hi] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1d, #Hl2d, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R2, %jd, %jm, %js2, %i02, %hd2, %hm2, %hs2, %γt2, %γk, %γl, %γh, %γc2, %nl2,
    %hf2, #HpR2, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl2, Hpk, #Hps, Htok1, Htk,
    Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, Hpv2⟩, #Hsn, #Hfl0⟩
  obtain ⟨hrd2, hown2, hcl2, hcur2, hrtup2, hne1⟩ := hf2
  obtain ⟨eγt, er', eγc⟩ : γo' = γt2 ∧ r' = d.prov ∧ γc' = γc2 := by
    simpa only [Prod.mk.injEq, runOpenedB, true_and] using hrtup2
  subst eγt; subst er'; subst eγc
  isimp only [runFileB] at Hpk
  icases Hpk with ⟨Hl1, Hslot1⟩
  ihave #Hcmt0 := Hcmt
  iunfold cmtInvKc at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  ihave #Hlast' : cmtInvLastR γB2 P (W γB2) (Pk γB2) (Pk γB2) (Pr γB2)
      (fun Dl Dn => iprop(srvRetired ρ1 ∨ restartPendingGuard γA (futPhys πJ γB2) (1 : Qp).half.half ∗ kbStageB c γc' g.γb d.prov Dl Dn))
      γo' (Hk γB2) $$ []
  · iExactEq Hlast; rfl
  isimp only [runTokenB] at Htok1
  imod writer_restartPending_access_tok γA s (futPhys πJ γB2) TRow.triv Lk ρ1 (1 : Qp).half.half
      γB2 P (W γB2) (Pk γB2) (Pk γB2) (Pr γB2) i1 (kbStageB c γc' g.γb d.prov) γo' (Hk γB2)
      ((⊤ \ ↑ciN) \ ↑dataBN) hM.2.1 hM.2.2 $$ [$HinvA $Hst $Hl1 $Hlast' $Htok1]
    with ⟨Hst, HwrJ, HbtJ, HmtJ, HcloseC⟩
  imodintro
  iframe Hnc Hst HwrJ HbtJ HmtJ
  iintro Hcu4'
  imod HcloseC $$ Hcu4' with ⟨Hl1, Htok1⟩
  imod HcloseD $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Hmr Hsc Hdbn Hl1 Hslot1 Htok1 Htk
      Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1d Hl2d Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.running none none u (γo', i1, d.prov, γc') false (some ρ1))
    iframe Hv' Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
    iframe Hsn Hfl0
    isplitr; · ipureintro; exact hpr
    iexists R2, jd, jm, js2, i02, hd2, hm2, hs2, γo', γk, γl, γh, γc', nl2
    isimp only [runTokenB]
    iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl2 Hps Htok1 Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
    isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl2, hcur2, rfl, hne1⟩
    isimp only [runFileB]; iframe Hl1 Hslot1
  imodintro
  iunfold openOutM
  dsimp only [md, restartPendingMd]
  iframe Hcmt0 Hdir
  iexists oc
  dsimp only [QcJOut]
  iframe Hv HR

/-- I-B, I-L. **Second (mutating) `SetBackend.specNC` swap AU (`SwapAu1`)** for `restartPendingMd`. -/
theorem bornRun_swap1_rt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (γo' γc' ρ1 gic' gout' : GName) (r' : Option Nat)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF) (s : ApplyState)
    (path : GoString) (γB2 : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i1 : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := restartPendingMd c γc' g.γb ρ1 r' γA πJ (1 : Qp).half.half gic' gout' γo';
    let QcJ := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗ R y);
    let QcJOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      openOutM path γB2 P W Pk noFsync QcJ i1 md Pr Hk -∗
      applyThreadQ γA (1 : Qp).half.half.half s -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γA s ∗
        dghostVar πJ.wr (DFrac.own 1) false ∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
        ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 ∗
        (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutM path γB2 P W Pk noFsync QcJOut i1 md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md QcJ QcJOut
  iintro #Hs #HinvA Hout Hst8 Hnc
  iunfold openOutM at Hout
  isimp only [md, restartPendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, Hcu8, Hcu4, HR⟩, Hdir⟩
  ihave Hst : applyThread γA s $$ [Hst8 Hcu8 Hcu4]
  · iapply applyThread_of_Q18 γA s $$ [$Hst8 $Hcu8 $Hcu4]
  iapply bornRun_swap_rt c img eqD L g γd γf WLb u γo' γc' ρ1 gic' gout' r'
    γA πJ Lk s path γB2 P W Pk noFsync R i1 Pr Hk $$ Hs HinvA [Hv HR Hdir] Hst Hnc
  iunfold openOutM
  dsimp only [restartPendingMd]
  iframe Hcmt Hdir
  iexists oc
  iframe Hv HR

/-- I-L, I-B, I-S. Distinct-`Pkh` (`openOutMH`) twin of `bornRun_swap_rt`. -/
theorem bornRun_swap_rtH (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (γo' γc' ρ1 gic' gout' : GName) (r' : Option Nat)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF) (s : ApplyState)
    (path : GoString) (γB2 : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i1 : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := restartPendingMd c γc' g.γb ρ1 r' γA πJ (1 : Qp).half.half gic' gout' γo';
    let QcJOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      openOutMH path γB2 P W Pk Pkh noFsync QcJOut i1 md Pr Hk -∗
      applyThread γA s -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γA s ∗
        dghostVar πJ.wr (DFrac.own 1) false ∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
        ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 ∗
        (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutMH path γB2 P W Pk Pkh noFsync QcJOut i1 md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md QcJOut
  iintro #Hs #HinvA Hout Hst Hnc
  iunfold openOutMH at Hout
  isimp only [md, restartPendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, HR⟩, Hdir⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨#HinvD, -, -⟩
  have hM := setBackend_masks
  imod inv_acc hM.1 $$ HinvD with ⟨Hi, HcloseD⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hi] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1d, #Hl2d, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R2, %jd, %jm, %js2, %i02, %hd2, %hm2, %hs2, %γt2, %γk, %γl, %γh, %γc2, %nl2,
    %hf2, #HpR2, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl2, Hpk, #Hps, Htok1, Htk,
    Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, Hpv2⟩, #Hsn, #Hfl0⟩
  obtain ⟨hrd2, hown2, hcl2, hcur2, hrtup2, hne1⟩ := hf2
  obtain ⟨eγt, er', eγc⟩ : γo' = γt2 ∧ r' = d.prov ∧ γc' = γc2 := by
    simpa only [Prod.mk.injEq, runOpenedB, true_and] using hrtup2
  subst eγt; subst er'; subst eγc
  isimp only [runFileB] at Hpk
  icases Hpk with ⟨Hl1, Hslot1⟩
  ihave #Hcmt0 := Hcmt
  iunfold cmtInvKcH at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  ihave #Hlast' : cmtInvLastR γB2 P (W γB2) (Pk γB2) (Pkh γB2) (Pr γB2)
      (fun Dl Dn => iprop(srvRetired ρ1 ∨ restartPendingGuard γA (futPhys πJ γB2) (1 : Qp).half.half ∗ kbStageB c γc' g.γb d.prov Dl Dn))
      γo' (Hk γB2) $$ []
  · iExactEq Hlast; rfl
  isimp only [runTokenB] at Htok1
  imod writer_restartPending_access_tok γA s (futPhys πJ γB2) TRow.triv Lk ρ1 (1 : Qp).half.half
      γB2 P (W γB2) (Pk γB2) (Pkh γB2) (Pr γB2) i1 (kbStageB c γc' g.γb d.prov) γo' (Hk γB2)
      ((⊤ \ ↑ciN) \ ↑dataBN) hM.2.1 hM.2.2 $$ [$HinvA $Hst $Hl1 $Hlast' $Htok1]
    with ⟨Hst, HwrJ, HbtJ, HmtJ, HcloseC⟩
  imodintro
  iframe Hnc Hst HwrJ HbtJ HmtJ
  iintro Hcu4'
  imod HcloseC $$ Hcu4' with ⟨Hl1, Htok1⟩
  imod HcloseD $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Hmr Hsc Hdbn Hl1 Hslot1 Htok1 Htk
      Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1d Hl2d Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.running none none u (γo', i1, d.prov, γc') false (some ρ1))
    iframe Hv' Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
    iframe Hsn Hfl0
    isplitr; · ipureintro; exact hpr
    iexists R2, jd, jm, js2, i02, hd2, hm2, hs2, γo', γk, γl, γh, γc', nl2
    isimp only [runTokenB]
    iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl2 Hps Htok1 Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
    isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl2, hcur2, rfl, hne1⟩
    isimp only [runFileB]; iframe Hl1 Hslot1
  imodintro
  iunfold openOutMH
  dsimp only [md, restartPendingMd]
  iframe Hcmt0 Hdir
  iexists oc
  dsimp only [QcJOut]
  iframe Hv HR

/-- I-B, I-L. Distinct-`Pkh` (`openOutMH`) twin of `bornRun_swap1_rt`. -/
theorem bornRun_swap1_rtH (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (γo' γc' ρ1 gic' gout' : GName) (r' : Option Nat)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF) (s : ApplyState)
    (path : GoString) (γB2 : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i1 : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := restartPendingMd c γc' g.γb ρ1 r' γA πJ (1 : Qp).half.half gic' gout' γo';
    let QcJ := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗ R y);
    let QcJOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      openOutMH path γB2 P W Pk Pkh noFsync QcJ i1 md Pr Hk -∗
      applyThreadQ γA (1 : Qp).half.half.half s -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γA s ∗
        dghostVar πJ.wr (DFrac.own 1) false ∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
        ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 ∗
        (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutMH path γB2 P W Pk Pkh noFsync QcJOut i1 md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md QcJ QcJOut
  iintro #Hs #HinvA Hout Hst8 Hnc
  iunfold openOutMH at Hout
  isimp only [md, restartPendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, Hcu8, Hcu4, HR⟩, Hdir⟩
  ihave Hst : applyThread γA s $$ [Hst8 Hcu8 Hcu4]
  · iapply applyThread_of_Q18 γA s $$ [$Hst8 $Hcu8 $Hcu4]
  iapply bornRun_swap_rtH c img eqD L g γd γf WLb u γo' γc' ρ1 gic' gout' r'
    γA πJ Lk s path γB2 P W Pk Pkh noFsync R i1 Pr Hk $$ Hs HinvA [Hv HR Hdir] Hst Hnc
  iunfold openOutMH
  dsimp only [restartPendingMd]
  iframe Hcmt Hdir
  iexists oc
  iframe Hv HR

end selRecoveryRt

section selActiveRt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L. Running pin and selected restart writer (`restartPendingKB`). -/
def selectedRestartRunCode (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (γ : ApplyNames) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (ρ : GName) (g : DataGB) (u : Nat) (r : GName × Ino × Option Nat × GName),
    ⌜gnAtB g γf ∧ r.2.1 = i ∧ u ≤ uint.nat a⌝ ∗ dataStoreB c img eqD L g γd γf WLb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (some ρ)) ∗
    selectedRestartWriterB c g.γb r γB ρ γ)

/-- I-S. The member and its selected restart writer between replacements. -/
def selectedRestartActive (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (γ : ApplyNames) : IProp GF :=
  iprop(selectedRestartRunCode c img eqD L γd γf WLb γB i a γ ∗ bornMember c L γd)

theorem selectedRestartActive_mono (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a a' : w64) (γ : ApplyNames) (hle : uint.Z a ≤ uint.Z a') :
    selectedRestartActive c img eqD L γd γf WLb γB i a γ ⊢
      selectedRestartActive c img eqD L γd γf WLb γB i a' γ := by
  iintro H
  iunfold selectedRestartActive at H
  iunfold selectedRestartActive
  icases H with ⟨Hrun, Hmem⟩
  iframe Hmem
  iunfold selectedRestartRunCode at Hrun
  iunfold selectedRestartRunCode
  icases Hrun with ⟨%ρ, %g, %u, %r, %hf, #Hs, Hv, #Hsw⟩
  iexists ρ, g, u, r
  iframe Hs Hv Hsw
  ipureintro
  refine ⟨hf.1, hf.2.1, Nat.le_trans hf.2.2 ?_⟩
  word

theorem selectedRestartActive_forget (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (γ : ApplyNames) :
    selectedRestartActive c img eqD L γd γf WLb γB i a γ ⊢
      bornActive c img eqD L γd γf WLb γB i a := by
  iintro H
  iunfold selectedRestartActive at H
  icases H with ⟨Hrun, Hmem⟩
  iunfold bornActive; iframe Hmem
  iunfold selectedRestartRunCode at Hrun
  icases Hrun with ⟨%ρ, %g, %u, %r, %hf, #Hs, Hv, #Hsw⟩
  iunfold bornRunCode
  iexists some ρ, g, u, r
  iframe Hs Hv
  isplitr; · ipureintro; exact hf
  iapply selectedRestartWriterB_forget c L γf g.γb r γB ρ γ $$ Hsw

end selActiveRt

end Skel
end etcd_dist
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).
I-L, I-B, I-F. **Saved runtime laws for D1b (`applySnapshot_walk`, `applySnapshot_walkCrash`,
`SnapSendBranch`, `StopShutdown`, `StopCrash`)** (`#92 7701181079`, `7701216670`):
* **CIP & TM projections and read-agreement laws**:
  - `ciSavedAt_rtProj`, `ciSavedFreshAt_rtProj`: uniform projection `CIP ⊢ srvCIP ∗ (⌜rt = 0⌝ ∨ □ srvRtCert)`
    (needed because `isCI` is invariant in its predicate `P`, `InvCindex.lean:240`, so fresh-booted servers
    keep `isCI _ _ (ciSavedFresh ...)` even after snapshot swaps).
  - `rtMeta_to_metaTMR`, `freshRtMeta_to_metaTMR`: for consumers that only consume `batchLockInv`
    (`snapObsAR`, `stop_obs`).
  - `rtMeta_agree_read`, `freshRtMeta_agree_read`, `freshRtMeta_agree_pub`, `freshRtMeta_agree_read_pub`:
    read-agreement returning the unchanged `TM` + `metaIs st.S m` (e.g., `SnapSendBranch:322`); the `_pub`
    variants use `latePublished lw` (from `srvLatePub_latePublished`) and need no claim-key `hc` hypothesis.
* **(d) Runtime snapshot creation (`snapCreateLawTM`)**:
  - `dsRt_of_metaIs_snap`: purely derives `dsRt cl (some (uint.nat j)) D` from `metaIs D (j, tI)` via the
    third disjunct of `dsRt`.
  - `snap_createR_rt_snap`, `snap_createR_freshRt_snap`: runtime `snapCreateLawTM` at explicit `Ir`, `Q`, `Pr`.
* **(e) Saved runtime `hooksOk`, `srvFreezeCert`, and actual-prefix `srvPrI` seeding**:
  - `ci_hook_runRt_CIP`, `ci_saveRtG_CIP`, `ci_saveRt_CIP`, `hooksOk_server_rt_CIP`, `hooksOk_server_rt_plain_CIP`:
    CIP-parametric `hooksOk` at `rtMeta cl prv`, handling BOTH `ciSaved` (restart) and `ciSavedFresh` (fresh).
  - `openSeed_hooksWriter_rtI_CIP`, `openSeed_hooksWriter_rtI_saved`, `openSeed_hooksWriter_rtI_savedFresh`:
    crash-walk saved runtime `hooksOk` at `srvPrI` + `openSeedHkI` + `writerLink` (starting from
    `openSeed_hooksWriter_rtI` and the hooks conjunct of `openCertBRRt_bootOpenLawRPTM`).
  - `openSeed_freezeCert_rtI`: companion `srvFreezeCert` for `srvHookLock_cert`.
  - `srvPrI_of_snapRecv`, `srvPr_of_snapRecv`: seeds `srvPrI`/`srvPr` directly on the actual received prefix
    `A'` from `specSnapM`'s unpacked image facts + `alarm`/`lease` bucket presence (`.isSome`) + `γr.raft.ai0 = 0`.
* **Saved freeze/stop instances (`commitReq_freeze`, `commitReq_freezeAt`, `commitReqD_freezeAt`)**:
  - `ci_hook_freeze_run_rt`, `ci_saveFreeze_rt`, `ci_saveFreezeReq_rt`, `commitReq_freeze_rt`,
    `commitReq_freezeAt_rt`, `commitReqD_freezeAt_rt` (for `rtMeta cl r` + any `CIP` with `hCP`).
  - `ci_hook_freeze_run_freshRt_pub`, `ci_saveFreeze_freshRt_pub`, `ci_saveFreezeReq_freshRt_pub`,
    `commitReq_freeze_freshRt_pub`, `commitReq_freezeAt_freshRt_pub`, `commitReqD_freezeAt_freshRt_pub`
    (for pre-snapshot fresh `freshRtMeta cl r lw` + `latePublished lw`, any `CIP` with `hCP`, no `hc` needed).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshRtMeta
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FreezeLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapAuthRecover
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageNonEmpty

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

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-! ### 1. CIP & TM projections and read-agreement laws -/

/-- I-L, I-B. Projection from `ciSavedAt gBoot cl` to `srvCIP` + raft-term certificate (drops `bootOpen`). -/
theorem ciSavedAt_rtProj (gBoot : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) :
    ciSavedAt (GF := GF) gBoot cl greg gdn k tm rt ⊢
      srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt) := by
  iunfold ciSavedAt
  iintro ⟨#Hp, (⟨%hz, -⟩ | #Hc)⟩
  · iframe Hp; ileft; ipureintro; exact hz
  · iframe Hp; iright; iexact Hc

/-- I-L, I-B. Projection from `ciSavedFreshAt gBoot lw cl` to `srvCIP` + raft-term certificate
(drops `bootOpen` and the fresh `latePublished` conjunct). -/
theorem ciSavedFreshAt_rtProj (gBoot lw : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) :
    ciSavedFreshAt (GF := GF) gBoot lw cl greg gdn k tm rt ⊢
      srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt) := by
  iunfold ciSavedFreshAt
  iintro ⟨#H, -⟩
  iapply ciSavedAt_rtProj gBoot cl greg gdn k tm rt
  iexact H

/-- I-L, I-B. Drop `dsRt` from `rtMeta` to recover `metaTMR` (for `snapObsAR` and `stop_obs`). -/
theorem rtMeta_to_metaTMR (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (m : MetaCI) :
    rtMeta (GF := GF) cl r π γ P Ir Q m ⊢ metaTMR cl π γ P Ir Q m := by
  iunfold rtMeta
  rw [metaTMR_unfold]
  iintro ⟨⟨%D, Hk, %hm, Hck, #Hrk, -⟩, HIr⟩
  iframe HIr
  iexists D
  iframe Hk Hck Hrk
  ipureintro; exact hm

/-- I-L, I-B. Drop `dsRt` and `freshMetaMarker` from `freshRtMeta` to recover `metaTMR`
(for `snapObsAR` and `stop_obs`). -/
theorem freshRtMeta_to_metaTMR (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    (P : BParams) (Ir : IProp GF) (Q : w64 → IProp GF) (m : MetaCI) :
    freshRtMeta (GF := GF) cl r lw π γ P Ir Q m ⊢ metaTMR cl π γ P Ir Q m := by
  iunfold freshRtMeta
  rw [metaTMR_unfold]
  iintro ⟨⟨%D, Hk, %hm, Hck, #Hrk, -, -⟩, HIr⟩
  iframe HIr
  iexists D
  iframe Hk Hck Hrk
  ipureintro; exact hm

/-- I-L, I-B. Read-agreement at `rtMeta`: returns the unchanged `rtMeta` together with `metaIs st.S m`
(for `SnapSendBranch:322` / `commitReqD_freezeAt`). -/
theorem rtMeta_agree_read (cl : Cluster) (r : Option Nat) (π : ApplyPhys) (γ : BNames) {P : BParams}
    (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ rtMeta cl r π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ rtMeta cl r π γ P Ir Q m ∗ ⌜metaIs st.S m⌝ := by
  iintro ⟨Hl, HTM⟩
  icases rtMeta_agree cl r π γ hP b st m Ir Q $$ [$Hl $HTM]
    with ⟨Hl, Hk, %hm, Hck, #Hrk, #Hds, HIr, Hq, HQ⟩
  iframe Hl
  isplitl [Hk Hck HIr Hq HQ]
  · iunfold rtMeta
    iframe HIr Hq HQ
    iexists st.S
    iframe Hk Hck Hrk Hds
    ipureintro; exact hm
  · ipureintro; exact hm

/-- I-L, I-B. Read-agreement at `freshRtMeta` (with claim-key hook bit `hc`, e.g. `KBReal.P d`):
returns the unchanged `freshRtMeta` together with `metaIs st.S m`. -/
theorem freshRtMeta_agree_read (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    {P : BParams} (hP : ciKeys P)
    (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m ∗ ⌜metaIs st.S m⌝ := by
  iintro ⟨Hl, HTM⟩
  icases freshRtMeta_agree cl r lw π γ hP hc b st m Ir Q $$ [$Hl $HTM]
    with ⟨Hl, Hk, %hm, Hck, #Hrk, #Hds, #Hmk, HIr, Hq, HQ⟩
  iframe Hl
  isplitl [Hk Hck HIr Hq HQ]
  · iunfold freshRtMeta
    iframe HIr Hq HQ
    iexists st.S
    iframe Hk Hck Hrk Hds Hmk
    ipureintro; exact hm
  · ipureintro; exact hm

/-- I-L, I-B. Post-publication `freshRtMeta_agree`: given `latePublished lw` (from `srvLatePub_latePublished`
in `isServerM`/`isServerC`), requires NO claim-key hook bit `hc` on `P`. -/
theorem freshRtMeta_agree_pub (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    {P : BParams} (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    latePublished lw ∗ batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ ∗ metaCk π P st.S ∗
        metaRkOk cl π m (metaRaftTermOf st.S) ∗ dsRt cl r st.S ∗ freshMetaMarker lw st.S ∗
        Ir ∗ srvLockQ π.q m.1 ∗ Q m.1 := by
  iintro ⟨#Hpub, Hl, HT⟩
  iunfold freshRtMeta at HT
  icases HT with ⟨⟨%D, Hk, %hm, Hck, #Hrk, #Hd, -⟩, HIr⟩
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
  isplitr
  · ipureintro; exact hs
  · iunfold freshMetaMarker; iright; iexact Hpub

/-- I-L, I-B. Post-publication read-agreement at `freshRtMeta`: returns the unchanged `freshRtMeta`
together with `metaIs st.S m`, with NO `hc` hypothesis on `P`. -/
theorem freshRtMeta_agree_read_pub (cl : Cluster) (r : Option Nat) (lw : GName) (π : ApplyPhys) (γ : BNames)
    {P : BParams} (hP : ciKeys P) (b : Loc) (st : BSess) (m : MetaCI) (Ir : IProp GF) (Q : w64 → IProp GF) :
    latePublished lw ∗ batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ freshRtMeta cl r lw π γ P Ir Q m ∗ ⌜metaIs st.S m⌝ := by
  iintro ⟨#Hpub, Hl, HTM⟩
  icases freshRtMeta_agree_pub cl r lw π γ hP b st m Ir Q $$ [$Hpub $Hl $HTM]
    with ⟨Hl, Hk, %hm, Hck, #Hrk, #Hds, #Hmk, HIr, Hq, HQ⟩
  iframe Hl
  isplitl [Hk Hck HIr Hq HQ]
  · iunfold freshRtMeta
    iframe HIr Hq HQ
    iexists st.S
    iframe Hk Hck Hrk Hds Hmk
    ipureintro; exact hm
  · ipureintro; exact hm

/-! ### 2. (d) Runtime snapshot creation (`snapCreateLawTM`) -/

/-- I-L, I-B. Purely derive `dsRt cl (some (uint.nat j)) D` for any received snapshot satisfying `metaIs D (j, tI)`
(third disjunct of `dsRt` in `skel/DbCert.lean`). -/
theorem dsRt_of_metaIs_snap (cl : Cluster) (D : Data) (j tI : w64) (hm : metaIs D (j, tI)) :
    ⊢ dsRt (GF := GF) cl (some (uint.nat j)) D := by
  iunfold dsRt
  iright; iright
  ipureintro
  rw [metaIdx_of_metaIs hm]

/-- I-L, I-B. Runtime `snapCreateLawTM` for `applySnapshot_walk` / `applySnapshot_walkCrash` at
`rtMeta cl (some (uint.nat π0.m0.1))` with explicit `Ir`, `Q`, `Pr`, requiring NO boot receipt or network fact. -/
theorem snap_createR_rt_snap (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (D : Data) (W : IProp GF) (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF := TLink.triv)
    (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True)) :
    ⊢ snapCreateLawTM cl (rtMeta cl (some (uint.nat π0.m0.1))) γA π0 P D W Lk Ir Q Pr := by
  iapply snap_createR_rt cl (some (uint.nat π0.m0.1)) γA π0 P D W hm hr hP hrs Lk Ir Q Pr
  iapply dsRt_of_metaIs_snap cl D π0.m0.1 π0.m0.2 hm

/-- I-L, I-B. Fresh post-publication twin of `snap_createR_rt_snap` at `freshRtMeta cl (some (uint.nat π0.m0.1)) lw`
(from `srvLatePub lw γr E` already in `isServerM`). -/
theorem snap_createR_freshRt_snap (cl : Cluster) (lw : GName) (γr : ReadNames) (E : apply.AEnv GF)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (W : IProp GF)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P)
    (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hrs : π0.rs = γA.ci.rs)
    (Lk : TLink GF := TLink.triv)
    (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True)) :
    srvLatePub (GF := GF) lw γr E ⊢
      snapCreateLawTM cl (freshRtMeta cl (some (uint.nat π0.m0.1)) lw) γA π0 P D W Lk Ir Q Pr := by
  iintro #Hlp
  ihave #Hpub := srvLatePub_latePublished lw γr E $$ Hlp
  iapply snap_createR_freshRt cl (some (uint.nat π0.m0.1)) lw γA π0 P D W hm hr hP hc hrs Lk Ir Q Pr
  isplitr
  · iapply dsRt_of_metaIs_snap cl D π0.m0.1 π0.m0.2 hm
  · iunfold freshMetaMarker; iright; iexact Hpub

/-! ### 3. (e) Saved runtime `hooksOk`, `srvFreezeCert`, and actual-prefix `srvPrI` seeding -/

section runtime_hooks
variable {Rw : TRow GF}

/-- I-L, I-B. CIP-parametric `ci_hook_runRt`: works for ANY `CIP` projecting to `srvCIP ∗ (⌜rt = 0⌝ ∨ □ srvRtCert)`
(covering both restart `ciSavedAt` and fresh `ciSavedFreshAt` without requiring `isCI` monotonicity). -/
theorem ci_hook_runRt_CIP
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
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st.S) ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HPr, %Hpre⟩ HΦ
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
    isplitl [HTMR]
    · iexact HTMR
    iapply termOk_after_save $$ Htm Hkd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

/-- I-L, I-B. CIP-parametric `ci_saveRtG`. -/
theorem ci_saveRtG_CIP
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
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  unfold storage.saveSpec
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, HPr, %Hpre, Hpay⟩ HΦ
  imod batchLockInv_resolve (Lk := Lk) γA (rtMeta cl r γA.ph γ P Ir Q) γ P b st stop m u $$ [$Hinv $Hrl] Hbl Hl Hpay
    with ⟨#Hreg, Hbl, Hl, Hpay⟩
  iapply (ci_hook_runRt_CIP (Rw := Rw) cl r CIP hCP hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st Lk Ir Q hQ
      Pr Hc Hk hHk Pb) $$ [] [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HPr HHk Hpay
  ipureintro; exact hookSaveStep_of_run hH Hr

/-- I-L, I-B. CIP-parametric `ci_saveRt`. -/
theorem ci_saveRt_CIP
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
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗
      inv applyN (consInv γA Rw Lk) ∗ regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  iapply ci_saveRtG_CIP (Rw := Rw) cl r CIP hCP hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP hH Lk Ir Q hQ
    Pr Hc Hk hHk Pb
  iframe Hpkg Hsch Hcpkg Ht Hci Htp Hinv Hrl Hlc
  iintro !> %_ %_ %_ _; iexact Hb

/-- I-L, I-B. CIP-parametric `hooksOk_server_rt`: saved runtime `hooksOk` law (e) at `rtMeta cl prv`,
working identically for restart (`ciSavedAt`) and fresh (`ciSavedFreshAt`). -/
theorem hooksOk_server_rt_CIP (prv : Option Nat)
    (cl : Cluster)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams)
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
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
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
  iapply ci_saveRt_CIP (Rw := Rw) cl prv CIP hCP hSave hPut hUR hID hName hSafe (γA.withPh (futPhys π0 γ)) ci γ P (W γ) _ b
    t hP hH Lk (Ir γ) (Q γ) (hQ γ) (Pr γ) (Hc γ) (Hs γ) (hHs γ) (Pr γ)
  ihave #Hinv' : inv applyN (consInv (γA.withPh (futPhys π0 γ)) Rw Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γ)) Rw Lk = consInv γA Rw Lk from rfl]; iexact Hinv
  ihave #Hlcγ := Hlc $$ %γ
  ihave #Hci' : isCI ci (γA.withPh (futPhys π0 γ)).ci (CIP (γA.withPh (futPhys π0 γ)).reg (γA.withPh (futPhys π0 γ)).dn) $$ []
  · iExactEq Hci; rfl
  iframe Hbpkg Hsch Hcpkg Hb Ht Hci' Htp Hinv' Hrl Hlcγ

/-- I-L, I-B. Plain-walk (`SnapApplyWalk.lean:493`) saved runtime `hooksOk` at `rtMeta cl prv`,
`Pr := True`, `Hk := True`, any `Lk`, and any `CIP` projecting to `srvCIP ∗ (⌜rt = 0⌝ ∨ □ srvRtCert)`. -/
theorem hooksOk_server_rt_plain_CIP (prv : Option Nat)
    (cl : Cluster)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams)
    (W : backend.BNames → IProp GF) (bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P)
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
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (rtMeta cl prv (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh) (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8⟩
  iapply (hooksOk_server_rt_CIP (Rw := Rw) prv cl CIP hCP hOn hSave hPut hUR hID hName hSafe
    γA π0 ci P W bh lgh hP hH (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True))
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    (fun _ _ _ _ _ => by iintro -; iintro !>; itrivial)
    (fun _ _ _ _ => .rfl) Lk Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  iintro !> %γB
  iapply lkCertW_true

/-- I-L, I-B. Crash-walk saved runtime `hooksOk` (item (e), `#7701216670`): CIP-parametric generalization of
`openSeed_hooksWriter_rtI` (`SaveRtCert.lean:1110`) and the hooks conjunct of `openCertBRRt_bootOpenLawRPTM`
(`RestartRtLinked.lean:355`), covering BOTH restart (`ciSavedAt`) and fresh (`ciSavedFreshAt`) at
`rtMeta cl prv`, `srvPrI`, `openSeedHkI`, and `writerLink`. -/
theorem openSeed_hooksWriter_rtI_CIP (prv : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP γr.raft.raft.cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert γr.raft.raft.cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : BNames → IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos γr.raft.raft.cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) ∗ srvRaftLogInv γr.raft ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB))
          (rtMeta γr.raft.raft.cl prv (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun _ => srvPrI γr k0 π0.ls) (openSeedHkI γr k0 γA π0 P) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hlog⟩
  iapply (hooksOk_server_rt_CIP (Rw := TRow.triv) prv γr.raft.raft.cl CIP hCP
    hOn hSave hPut hUR hID hName hSafe
    γA π0 ci P W bh lgh hP hH (fun _ => srvPrI γr k0 π0.ls)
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

/-- I-L, I-B. Specialization of `openSeed_hooksWriter_rtI_CIP` to restart `ciSaved gBoot`. -/
theorem openSeed_hooksWriter_rtI_saved (gBoot : GName) (prv : Option Nat)
    (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : BNames → IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P)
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
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB))
          (rtMeta γr.raft.raft.cl prv (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun _ => srvPrI γr k0 π0.ls) (openSeedHkI γr k0 γA π0 P) :=
  openSeed_hooksWriter_rtI_CIP prv (ciSavedAt gBoot γr.raft.raft.cl) γr k0 lw γl
    (ciSavedAt_rtProj gBoot γr.raft.raft.cl) hOn hSave hPut hUR hID hName hSafe
    γA π0 ci P W bh lgh hP hH Ir Q hQ

/-- I-L, I-B. Specialization of `openSeed_hooksWriter_rtI_CIP` to fresh `ciSavedFresh gBoot lw`. -/
theorem openSeed_hooksWriter_rtI_savedFresh (gBoot : GName) (prv : Option Nat)
    (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : BNames → IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (ciSavedFresh gBoot lw γr.raft.raft.cl γA) ∗ srvTermPos γr.raft.raft.cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) ∗ srvRaftLogInv γr.raft ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB))
          (rtMeta γr.raft.raft.cl prv (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun _ => srvPrI γr k0 π0.ls) (openSeedHkI γr k0 γA π0 P) :=
  openSeed_hooksWriter_rtI_CIP prv (ciSavedFreshAt gBoot lw γr.raft.raft.cl) γr k0 lw γl
    (ciSavedFreshAt_rtProj gBoot lw γr.raft.raft.cl) hOn hSave hPut hUR hID hName hSafe
    γA π0 ci P W bh lgh hP hH Ir Q hQ

/-- I-L, I-B. Companion `srvFreezeCert` for `openSeedHkI` + `srvPrI` at the new generation
`γA.withPh (futPhys π0 γB)` (pairs with `isBackendS ... (openSeedHkI ...)` to build `srvHookLock_cert`). -/
theorem openSeed_freezeCert_rtI (γr : ReadNames) (k0 : Nat) (L0 : TLink GF) (γl : GName)
    (γA : ApplyNames) (π0 : ApplyPhys) (γB : BNames) (P : BParams) (hH : storage.hooksParams P) :
    inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv (writerLink L0 γr k0 γl)) ∗
      srvRaftLogInv γr.raft ⊢
      srvFreezeCert (γA.withPh (futPhys π0 γB)) P (srvPrI γr k0 π0.ls) (openSeedHkI γr k0 γA π0 P γB) := by
  iintro ⟨#Hinv, #Hlog⟩
  iapply (srvFreezeCert_of (Rw := TRow.triv) (γA.withPh (futPhys π0 γB)) (writerLink L0 γr k0 γl) P
    (srvPrI γr k0 π0.ls) (ilCertI γr k0 (uint.nat π0.m0.1)) (openSeedHkI γr k0 γA π0 P γB))
  iframe Hinv
  isplitr
  · iapply lkCertW_writerI (γA.withPh (futPhys π0 γB)) L0 γr k0 γl $$ Hlog
  isplitr
  · iintro !> %S %mm %hm #Hc !>
    have he : bkImage.metaIdxOf S = mm.1 := by rw [← metaIdx_of_metaIs hm]; rfl
    iunfold openSeedHkI
    ileft; rw [he]; iexact Hc
  · iintro !> %st1 %st' %hs #Hk
    rcases hs with rfl | ⟨vb, rfl⟩
    · iexact Hk
    have hv : rbData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        rbData P st1.S := rbData_put_other st1 _ _ _ false hH.2.2.2.2
    have hi : bkImage.metaIdxOf
        (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        bkImage.metaIdxOf st1.S := by
      unfold bkImage.metaIdxOf; simp only [BSess.put]; rw [dget_put]
      have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
      simp [hk]
    iunfold openSeedHkI at Hk
    iunfold openSeedHkI
    rw [hv, hi]; iexact Hk

/-- I-L. Seed `srvPrI` directly on the actual received prefix `A'` from `specSnapM`'s unpacked image facts
(`snapRestImgM`, `hcatch`, `imageLeasesAtM`, `halarm`, `authBucketsAt`) plus `alarm`/`lease` bucket presence
(`.isSome`, from `bkRestAtL` at `SnapRecvFacts`) and `γr.raft.ai0 = 0` (`specSnapU`). -/
theorem srvPrI_of_snapRecv (γr : ReadNames) (k0 : Nat) (P : BParams) (D : Data) (j : w64) (γls : GName)
    (A' : List EntryModel)
    (hstart : γr.raft.ai0 = W64 0)
    (hiA : uint.Z j = uint.Z γr.raft.ai0 + A'.length)
    (hrest : snapRestImgM γr P D A')
    (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
      restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
    (hlease : imageLeasesAtM γr P D A')
    (halarm : ((rbData P D).lookup go!"alarm").getD ∅ = ∅)
    (halarmSome : ((rbData P D).lookup go!"alarm").isSome)
    (hleaseSome : ((rbData P D).lookup go!"lease").isSome)
    (hauth : authBucketsAt (kvAuth γr.kv A') (rbData P D)) :
    srvRLogLb (GF := GF) γr.raft A' ∗ monoNatAuthOwn γls (1 : Qp).half (uint.nat j) ⊢
      srvPrI γr k0 γls (rbData P D) := by
  have hlen : uint.nat j = A'.length := by
    rw [hstart, show uint.Z (W64 0) = 0 from rfl, Int.zero_add] at hiA
    word
  iintro ⟨#HA', Hls⟩
  iunfold srvPrI
  iexists A'
  iframe HA'
  isplitl [Hls]
  · rw [← hlen]; iexact Hls
  ipureintro
  unfold restImgI
  constructor
  · unfold bkRestAtNALk
    rcases hlease with ⟨f, hft, hle⟩
    refine ⟨f, hft, fun n hn hna => ?_⟩
    rw [hcatch]
    by_cases hnl : n = go!"lease"
    · subst hnl
      have hs := restLeasesWith_lease_isSome' f (kvLeases γr.kv (γr.raft.pre ++ A')).ids
        (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
        (by rw [restModel_lease]; rfl)
      have hle' : ((rbData P D).lookup go!"lease").getD ∅ =
          ((apply.restLeasesWith f (kvLeases γr.kv (γr.raft.pre ++ A')).ids
            (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))).bk.lookup go!"lease").getD ∅ := hle
      cases h1 : (rbData P D).lookup go!"lease" with
      | none => rw [h1] at hleaseSome; cases hleaseSome
      | some v1 =>
        cases h2 : (apply.restLeasesWith f (kvLeases γr.kv (γr.raft.pre ++ A')).ids
            (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))).bk.lookup go!"lease" with
        | none =>
          rw [show mvcc.leaseName = go!"lease" from rfl, h2] at hs
          cases hs
        | some v2 =>
          rw [h1, h2] at hle'
          simp only [Option.getD_some] at hle'
          exact congrArg some hle'
    · rw [restLeasesWith_lookup_other _ _ _ n (fun e => hnl (e.symm.trans rfl))]
      have h0 := hrest n hna
      by_cases hna' : n = go!"alarm"
      · subst hna'
        rw [GMap.lookup_insert] at h0
        cases h1 : (rbData P D).lookup go!"alarm" with
        | none => rw [h1] at halarmSome; cases halarmSome
        | some v1 =>
          rw [h1] at halarm
          simp only [Option.getD_some] at halarm
          rw [halarm, h0]
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hna'), GMap.lookup_insert_ne _ _ (Ne.symm hnl)] at h0
        exact h0.symm
  · have hae : kvAuth γr.kv A' = (srvImgModelOn γr A').2.2.2.2 := by
      unfold kvAuth kvFold claimMask
      exact kvRaftOfOn_claimMaskFrom_fst _ _ _ _ _ _ rfl
    rw [← hae]
    exact hauth

/-- I-L. Weakening of `srvPrI_of_snapRecv` to `srvPr`. -/
theorem srvPr_of_snapRecv (γr : ReadNames) (k0 : Nat) (P : BParams) (D : Data) (j : w64) (γls : GName)
    (A' : List EntryModel)
    (hstart : γr.raft.ai0 = W64 0)
    (hiA : uint.Z j = uint.Z γr.raft.ai0 + A'.length)
    (hrest : snapRestImgM γr P D A')
    (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
      restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
    (hlease : imageLeasesAtM γr P D A')
    (halarm : ((rbData P D).lookup go!"alarm").getD ∅ = ∅)
    (halarmSome : ((rbData P D).lookup go!"alarm").isSome)
    (hleaseSome : ((rbData P D).lookup go!"lease").isSome)
    (hauth : authBucketsAt (kvAuth γr.kv A') (rbData P D)) :
    srvRLogLb (GF := GF) γr.raft A' ∗ monoNatAuthOwn γls (1 : Qp).half (uint.nat j) ⊢
      srvPr γr k0 γls (rbData P D) := by
  iintro H
  iapply srvPrI_to_srvPr
  iapply srvPrI_of_snapRecv γr k0 P D j γls A' hstart hiA hrest hcatch hlease halarm halarmSome hleaseSome hauth
  iexact H

end runtime_hooks

/-! ### 4. Saved freeze/stop instances (`rtMeta` and `freshRtMeta`) -/

section freeze_rt
variable {Rw : TRow GF}

/-- I-L, I-B. Freeze-save hook run at `rtMeta cl r` and ANY `CIP` projecting to
`srvCIP ∗ (⌜rt = 0⌝ ∨ □ srvRtCert)` (covers both `ciSavedAt` and `ciSavedFreshAt`). -/
theorem ci_hook_freeze_run_rt (cl : Cluster) (r : Option Nat)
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
    (hP : ciKeys P) (st : BSess) (s : ApplyState) (hps : s.pending = false) (Lk : TLink GF := TLink.triv)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ applyThreadOpt γA qo s ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ freezeYOpt γA qo s ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv⟩ %Φ ⟨Hl, Hbl, Hst, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #Hreg, #Htm0⟩
  icases rtMeta_agree cl r γA.ph γ hP b st mm Ir Q $$ [$Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
    Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hb $Ht]
  ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
    [$Hpkg $Hsch $Hb $Ht]
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod applyRegd_of_threadOpt (Rw := Rw) γA qo s Lk $$ Hinv Hst with ⟨Hst, #Hrg⟩
  imod regd_mt_ge (Rw := Rw) γA mm.1 Lk $$ Hinv Hrg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (CIP γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend Hst HΦ HIr Hck]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iapply (commit_freeze_auOpt (Rw := Rw) (Lk := Lk) γA qo mm s _ hps) $$ Hinv Hmt Hpend Hst
  iintro %k %s' %Hmono %Hok Hmt Hpend #Hwd HY
  isplitr
  · ipureintro; exact Hmono
  isplitr; · iintro !> %_; iframe Hw Hwr
  iintro %tm %rtm #HP0 #HrsP HTM
  ihave #HP : (⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP0 with (%h0 | #H0)
    · ileft; ipureintro; exact h0
    · iright; iintro !>
      ihave ⟨#Hsc, -⟩ := hCP γA.reg γA.dn k tm rtm $$ H0
      iexact Hsc
  ihave %hrs := applyRegdF_rs γA $$ Hreg
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  imod (hook_pairP (Rw := Rw) cl γA mm k tm rtm Hge Hmono Lk) $$ Hinv Hrg Hmt HP with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP0 with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    · ihave ⟨-, #Hcert⟩ := hCP γA.reg γA.dn k tm rtm $$ Hp
      icases Hcert with (%hz | #Hc)
      · ileft; ipureintro; exact Or.inr hz
      · iright; iexact Hc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases rtMeta_pack cl r γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR $Hrt] with ⟨Hl, HTMR⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HY
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend Hreg
    isplitl [HTMR]
    · iexact HTMR
    iapply termOk_after_save γA mm k tm $$ Htm0 Hwd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

/-- I-L, I-B. Plain freeze `storage.saveReq` at `rtMeta cl r` (`ci_saveFreeze` twin). -/
theorem ci_saveFreeze_rt (cl : Cluster) (r : Option Nat)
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
    (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false)
    (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      storage.saveReq γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ (applyThreadOpt γA qo s) (freezeYOpt γA qo s) := by
  iintro #H
  unfold storage.saveReq
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, Hst, -, %Hpre, Hpay⟩ HΦ
  iapply (ci_hook_freeze_run_rt (Rw := Rw) cl r CIP hCP hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st s hps
    (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (qo := qo)) $$ H [Hl Hbl Hst]
  · iframe Hl Hbl Hst; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HY, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HY Hpay
  repeat (isplitr; · itrivial)
  ipureintro; exact hookSaveStep_of_run hH Hr

/-- I-L, I-B. Certified freeze `storage.saveReq` at `rtMeta cl r` (`FreezeLink.ci_saveFreezeReq` twin). -/
theorem ci_saveFreezeReq_rt (cl : Cluster) (r : Option Nat)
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
    (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false)
    (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hs : Data → IProp GF)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗ srvFreezeCert γA P Pr Hs ⊢
      storage.saveReq γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hs := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hcap⟩
  unfold storage.saveReq
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, Hst, HPr, %Hpre, Hpay⟩ HΦ
  iapply wp_fupd
  iapply (ci_hook_freeze_run_rt (Rw := Rw) cl r CIP hCP hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st s hps
    (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pb := Pr) (qo := qo)) $$ [] [Hl Hbl Hst]
  · iframe #
  · iframe Hl Hbl Hst; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HY, %Hr⟩
  have hrb : rbData P st'.S = rbData P st.S := Hr.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
  ihave HY : freezeYQ γA (qo.getD (1 : Qp).half) s $$ [HY]
  · rw [← freezeYOpt_eq_Q]; iexact HY
  iunfold freezeYQ at HY
  icases HY with ⟨Hst, Hmt4, Hfzt, Hcur⟩
  icombine Hmt Hmt4 gives %Heq
  obtain ⟨_, hmm⟩ := Heq
  icases rtMeta_agree_read cl r γA.ph γ hP b st' mm Ir Q $$ [$Hl $HTM] with ⟨Hl, HTM, %Hm⟩
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨#Hcap, -⟩
  imod Hcap $$ %qo %s %st'.S %mm %(And.intro Hm hmm) [Hst Hmt4 Hfzt Hcur] HPr with ⟨HY, HPr, #HHs⟩
  · rw [freezeYOpt_eq_Q]; iunfold freezeYQ; iframe
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl HPr HHs Hpay HY
  isplitl [Hmt HTM Htok Hreg Hterm]
  · iunfold batchLockInv; iexists mm; iframe
  ipureintro; exact hookSaveStep_of_run hH Hr

/-- I-L, I-B. Saved `commitReq_freeze` at `rtMeta cl r` (for `StopShutdown.lean:715`). -/
theorem commitReq_freeze_rt (cl : Cluster) (r : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.isBackendNH γ P W (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) iprop(True) b ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s) (freezeYOpt γA qo s) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hnh, #HbS, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b $$ HbS
  iunfold backend.isBackendNH at Hnh
  icases Hnh with ⟨%t, %rt, %tm, %db, %lg, #Ht, -, -, -, -, #Hhk, -⟩
  unfold backend.commitReq
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReq_backendHooks hOn γ P W _ b t bh _ lgh hH
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  iapply ci_saveFreeze_rt (Rw := Rw) cl r CIP hCP hSave hPut hUR hID hName hSafe γA ci γ P W _ b t hP hH s hps
    (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (qo := qo)
  iframe #

/-- Change only what the hook hands to the committing thread. This runs
under the batch lock after the final hook write and before commit. -/
private theorem hooksReqD_hold (γ : BNames) (P : BParams) (Pk Pkh : IProp GF)
    (b t : Loc) (h : GoInterface) (X Y : IProp GF) (F : Data → Prop)
    (Pr Hk : Data → IProp GF) :
    (□ (Y ∗ Pk ={⊤}=∗ Y ∗ Pkh)) ∗
      hooksReqD γ P Pk Pk iprop(True) b t h X (fun D => iprop(Y ∗ ⌜F D⌝)) Pr Hk ⊢
      hooksReqD γ P Pk Pkh iprop(True) b t h X (fun D => iprop(Y ∗ ⌜F D⌝)) Pr Hk := by
  unfold hooksReqD
  iintro ⟨#Hhold,%ho,%he,#Hrun⟩
  iexists ho
  isplitr; · ipureintro; exact he
  iintro !> %st %stop %m %u !> %Φ Hpre HΦ
  iapply wp_fupd
  iapply Hrun $$ %st %stop %m %u Hpre
  inext
  iintro ⟨%st',Hl,Hpk,-,⟨HY,%hf⟩,Hpr,#Hhk,Hpay,%hs⟩
  imod Hhold $$ [$HY $Hpk] with ⟨HY,Hheld⟩
  imodintro; iapply HΦ
  iexists st'; iframe Hl Hheld Hpr Hhk Hpay
  isplitl [HY]
  · isplitl [HY]; · iexact HY
    ipureintro; exact hf
  ipureintro; exact hs

/-- Stop needs the same freeze as snapshot send but does not inspect
the resulting file image. The hook still returns the held lock. -/
theorem commitReq_forgetImage (γ : BNames) (P : BParams) (Pk Pkh : IProp GF)
    (b : Loc) (X Y : IProp GF) (F : Data → Prop) (Pr Hk : Data → IProp GF) :
    commitReqD γ P Pk Pkh iprop(True) b X (fun D => iprop(Y ∗ ⌜F D⌝)) Pr Hk ⊢
      commitReq γ P Pk Pkh iprop(True) b X Y Pr Hk := by
  unfold commitReqD commitReq hooksReqD hooksReq
  iintro (#H | ⟨%t,%h,#Ht,#Hh,%ho,%he,#Hrun⟩)
  · ileft; iintro !> HX
    icases H $$ HX %(∅ : Data) with ⟨HY,-⟩
    iexact HY
  iright; iexists t,h; iframe Ht Hh
  iexists ho; isplitr; · ipureintro; exact he
  iintro !> %st %stop %m %u !> %Φ Hpre HΦ
  iapply Hrun $$ %st %stop %m %u Hpre
  inext
  iintro ⟨%st',Hl,Hpk,-,⟨HY,-⟩,Hpr,#Hhk,Hpay,%hs⟩
  iapply HΦ
  iexists st'; iframe Hl Hpk HY Hpr Hhk Hpay
  ipureintro; exact hs

/-- The same save proof works when the hook must leave extra evidence
until bbolt commits. The server supplies the conversion for this writer. -/
theorem commitReqD_freezeAt_rtHeld (Pkh : IProp GF) (cl : Cluster) (r : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    (□ (freezeYOpt γA qo s ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ={⊤}=∗
        freezeYOpt γA qo s ∗ Pkh)) ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        Pkh iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        Pkh iprop(True) b
        (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk := by
  iintro ⟨#Hhold,#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hhk, #HbS, #Hcap, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b Pr $$ HbS
  iunfold backend.isBackendS at HbS
  icases HbS with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  iunfold backend.hooksAt at Hhk
  unfold backend.commitReqD
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReqD_hold γ P _ Pkh b t _ _ (freezeYOpt γA qo s)
    (fun D => ∃ t : w64, metaIs D (ciEff γA s.k, t)) Pr Hk
  iframe Hhold
  iapply backend.hooksReqD_of_hooksReq γ P _ _ _ b t _ _ (freezeYOpt γA qo s) _ (fun st => by
    iintro ⟨Hl, Hpk, Hfz⟩
    iunfold batchLockInv at Hpk
    icases Hpk with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
    rw [freezeYOpt_eq_Q] at *
    iunfold freezeYQ at Hfz
    icases Hfz with ⟨Hst, Hmt4, Hfzt, Hcur⟩
    icombine Hmt Hmt4 gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    icases rtMeta_agree_read cl r γA.ph γ hP b st mm Ir Q $$ [$Hl $HTM] with ⟨Hl, HTM, %Hm⟩
    imodintro
    iframe Hl
    isplitl [Hmt HTM Htok Hreg Hterm]
    · iunfold batchLockInv; iexists mm; iframe
    iunfold freezeYQ
    iframe Hst Hmt4 Hfzt Hcur
    ipureintro
    refine ⟨mm.2, ?_⟩
    rw [← hmm]
    exact Hm)
  iapply hooksReq_backendHooksR hOn γ P W _ b t bh _ lgh hH _ _ Pr Hk Hk
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  isplitr
  · iapply ci_saveFreezeReq_rt (Rw := Rw) cl r CIP hCP hSave hPut hUR hID hName hSafe γA ci γ P W _ b t hP hH s hps
      (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pr := Pr) (Hs := Hk) (qo := qo)
    iframe #
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨-, #Hlast⟩
  iexact Hlast

/-- I-L, I-B. Saved `commitReqD_freezeAt` at `rtMeta cl r` (for `SnapSendBranch.lean:273`). -/
theorem commitReqD_freezeAt_rt (cl : Cluster) (r : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk := by
  iintro H
  iapply commitReqD_freezeAt_rtHeld (Rw := Rw) _ cl r CIP hCP hOn hSave hPut hUR hID hName hSafe
    γA ci γ P W b bh lgh hP hH s hps Lk Pr Hk Ir Q hQ qo
  isplitr
  · iintro !> Hpair; imodintro; iexact Hpair
  iexact H

/-- I-L, I-B. Saved `commitReq_freezeAt` at `rtMeta cl r` (for `StopCrash.lean:281`). -/
theorem commitReq_freezeAt_rt (cl : Cluster) (r : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q))
        (batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hk := by
  iintro H
  iapply commitReq_forgetImage γ P _ _ b _ _ (fun D => ∃ t : w64, metaIs D (ciEff γA s.k, t)) Pr Hk
  iapply commitReqD_freezeAt_rt (Rw := Rw) cl r CIP hCP hOn hSave hPut hUR hID hName hSafe
    γA ci γ P W b bh lgh hP hH s hps Lk Pr Hk Ir Q hQ qo $$ H

end freeze_rt

section freeze_fresh
variable {Rw : TRow GF}

/-- I-L, I-B. Post-publication freeze-save hook run at `freshRtMeta cl r lw` (for pre-snapshot fresh
generation): takes `latePublished lw` (from `srvLatePub_latePublished` in `isServerM`/`isServerC`) and
any `CIP` with `hCP`, requiring NO claim-key hook bit `hc` on `P`. -/
theorem ci_hook_freeze_run_freshRt_pub (cl : Cluster) (r : Option Nat) (lw : GName)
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
    (hP : ciKeys P) (st : BSess) (s : ApplyState) (hps : s.pending = false) (Lk : TLink GF := TLink.triv)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    latePublished lw ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗ applyThreadOpt γA qo s ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗ freezeYOpt γA qo s ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpub, #Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv⟩ %Φ ⟨Hl, Hbl, Hst, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #Hreg, #Htm0⟩
  icases freshRtMeta_agree_pub cl r lw γA.ph γ hP b st mm Ir Q $$ [$Hpub $Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, -, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
    Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hb $Ht]
  ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
    [$Hpkg $Hsch $Hb $Ht]
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod applyRegd_of_threadOpt (Rw := Rw) γA qo s Lk $$ Hinv Hst with ⟨Hst, #Hrg⟩
  imod regd_mt_ge (Rw := Rw) γA mm.1 Lk $$ Hinv Hrg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (CIP γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend Hst HΦ HIr Hck]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iapply (commit_freeze_auOpt (Rw := Rw) (Lk := Lk) γA qo mm s _ hps) $$ Hinv Hmt Hpend Hst
  iintro %k %s' %Hmono %Hok Hmt Hpend #Hwd HY
  isplitr
  · ipureintro; exact Hmono
  isplitr; · iintro !> %_; iframe Hw Hwr
  iintro %tm %rtm #HP0 #HrsP HTM
  ihave #HP : (⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP0 with (%h0 | #H0)
    · ileft; ipureintro; exact h0
    · iright; iintro !>
      ihave ⟨#Hsc, -⟩ := hCP γA.reg γA.dn k tm rtm $$ H0
      iexact Hsc
  ihave %hrs := applyRegdF_rs γA $$ Hreg
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  imod (hook_pairP (Rw := Rw) cl γA mm k tm rtm Hge Hmono Lk) $$ Hinv Hrg Hmt HP with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP0 with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    · ihave ⟨-, #Hcert⟩ := hCP γA.reg γA.dn k tm rtm $$ Hp
      icases Hcert with (%hz | #Hc)
      · ileft; ipureintro; exact Or.inr hz
      · iright; iexact Hc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases metaTMR_agree cl γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR]
    with ⟨Hl, Hhk', %hm', Hck', #Hrk', HIr'⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HY
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend Hreg
    isplitl [Hhk' Hck' HIr']
    · iunfold freshRtMeta
      isplitr [HIr']
      · iexists st'.S
        iframe Hhk' Hck' Hrk' Hrt
        isplitr; · ipureintro; exact hm'
        iunfold freshMetaMarker; iright; iexact Hpub
      · iExactEq HIr'; rw [metaAfterSave_fst]
    iapply termOk_after_save γA mm k tm $$ Htm0 Hwd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

/-- I-L, I-B. Plain freeze `storage.saveReq` at `freshRtMeta cl r lw` + `latePublished lw`. -/
theorem ci_saveFreeze_freshRt_pub (cl : Cluster) (r : Option Nat) (lw : GName)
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
    (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false)
    (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    latePublished lw ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      storage.saveReq γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ (applyThreadOpt γA qo s) (freezeYOpt γA qo s) := by
  iintro #H
  unfold storage.saveReq
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, Hst, -, %Hpre, Hpay⟩ HΦ
  iapply (ci_hook_freeze_run_freshRt_pub (Rw := Rw) cl r lw CIP hCP hSave hPut hUR hID hName hSafe
    γA ci γ P W Pk b t hP st s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (qo := qo)) $$ H [Hl Hbl Hst]
  · iframe Hl Hbl Hst; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HY, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HY Hpay
  repeat (isplitr; · itrivial)
  ipureintro; exact hookSaveStep_of_run hH Hr

/-- I-L, I-B. Certified freeze `storage.saveReq` at `freshRtMeta cl r lw` + `latePublished lw`. -/
theorem ci_saveFreezeReq_freshRt_pub (cl : Cluster) (r : Option Nat) (lw : GName)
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
    (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false)
    (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hs : Data → IProp GF)
    (qo : Option Qp := none) :
    latePublished lw ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗ srvFreezeCert γA P Pr Hs ⊢
      storage.saveReq γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hs := by
  iintro ⟨#Hpub, #Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hcap⟩
  unfold storage.saveReq
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, Hst, HPr, %Hpre, Hpay⟩ HΦ
  iapply wp_fupd
  iapply (ci_hook_freeze_run_freshRt_pub (Rw := Rw) cl r lw CIP hCP hSave hPut hUR hID hName hSafe
    γA ci γ P W Pk b t hP st s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pb := Pr) (qo := qo)) $$ [] [Hl Hbl Hst]
  · iframe #
  · iframe Hl Hbl Hst; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HY, %Hr⟩
  have hrb : rbData P st'.S = rbData P st.S := Hr.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
  ihave HY : freezeYQ γA (qo.getD (1 : Qp).half) s $$ [HY]
  · rw [← freezeYOpt_eq_Q]; iexact HY
  iunfold freezeYQ at HY
  icases HY with ⟨Hst, Hmt4, Hfzt, Hcur⟩
  icombine Hmt Hmt4 gives %Heq
  obtain ⟨_, hmm⟩ := Heq
  icases freshRtMeta_agree_read_pub cl r lw γA.ph γ hP b st' mm Ir Q $$ [$Hpub $Hl $HTM] with ⟨Hl, HTM, %Hm⟩
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨#Hcap, -⟩
  imod Hcap $$ %qo %s %st'.S %mm %(And.intro Hm hmm) [Hst Hmt4 Hfzt Hcur] HPr with ⟨HY, HPr, #HHs⟩
  · rw [freezeYOpt_eq_Q]; iunfold freezeYQ; iframe
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl HPr HHs Hpay HY
  isplitl [Hmt HTM Htok Hreg Hterm]
  · iunfold batchLockInv; iexists mm; iframe
  ipureintro; exact hookSaveStep_of_run hH Hr

/-- I-L, I-B. Saved `commitReq_freeze` at `freshRtMeta cl r lw` + `latePublished lw` (`StopShutdown.lean:715`). -/
theorem commitReq_freeze_freshRt_pub (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    latePublished lw ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.isBackendNH γ P W (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s) (freezeYOpt γA qo s) := by
  iintro ⟨#Hpub, #Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hnh, #HbS, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b $$ HbS
  iunfold backend.isBackendNH at Hnh
  icases Hnh with ⟨%t, %rt, %tm, %db, %lg, #Ht, -, -, -, -, #Hhk, -⟩
  unfold backend.commitReq
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReq_backendHooks hOn γ P W _ b t bh _ lgh hH
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  iapply ci_saveFreeze_freshRt_pub (Rw := Rw) cl r lw CIP hCP hSave hPut hUR hID hName hSafe
    γA ci γ P W _ b t hP hH s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (qo := qo)
  iframe #

/-- I-L, I-B. Saved `commitReq_freezeAt` at `freshRtMeta cl r lw` + `latePublished lw` (`StopCrash.lean:281`). -/
theorem commitReq_freezeAt_freshRt_pub (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    latePublished lw ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hk := by
  iintro ⟨#Hpub, #Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hhk, #HbS, #Hcap, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b Pr $$ HbS
  iunfold backend.isBackendS at HbS
  icases HbS with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  iunfold backend.hooksAt at Hhk
  unfold backend.commitReq
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReq_backendHooksR hOn γ P W _ b t bh _ lgh hH _ _ Pr Hk Hk
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  isplitr
  · iapply ci_saveFreezeReq_freshRt_pub (Rw := Rw) cl r lw CIP hCP hSave hPut hUR hID hName hSafe
      γA ci γ P W _ b t hP hH s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pr := Pr) (Hs := Hk) (qo := qo)
    iframe #
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨-, #Hlast⟩
  iexact Hlast

/-- I-L, I-B. Persistent-context lift of `hooksReq` to `hooksReqD` (allows framing persistent
context such as `latePublished lw` into the post-save observation). -/
private theorem hooksReqD_of_hooksReq_persist (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc)
    (h : GoInterface) (X Y0 : IProp GF) (Y : Data → IProp GF)
    {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    □ (∀ st : BSess, batchLocked (GF := GF) γ P b st ∗ Pkh ∗ Y0 -∗
        |={⊤}=> batchLocked γ P b st ∗ Pkh ∗ Y st.S) ∗
      backend.hooksReq (GF := GF) γ P Pk Pkh Sv b t h X Y0 Pr Hk ⊢
      backend.hooksReqD γ P Pk Pkh Sv b t h X Y Pr Hk := by
  unfold backend.hooksReq backend.hooksReqD
  iintro ⟨#hY, %ho, %Hho, #Hs⟩
  iexists ho
  isplitr
  · ipureintro; exact Hho
  iintro !> %st %stop %m %u !> %Φ Hpre HΦ
  iapply wp_fupd
  iapply Hs $$ %st %stop %m %u Hpre
  iintro !> ⟨%st', Hl, HPkh, HSv, HY0, HPr, #HHk, Hpay, %Hstep⟩
  imod hY $$ %st' [$Hl $HPkh $HY0] with ⟨Hl, HPkh, HY⟩
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl HPkh HSv HY HPr HHk Hpay
  ipureintro; exact Hstep

/-- I-L, I-B. Saved `commitReqD_freezeAt` at `freshRtMeta cl r lw` + `latePublished lw` (`SnapSendBranch.lean:273`). -/
theorem commitReqD_freezeAt_freshRt_pub (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    latePublished lw ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk := by
  iintro ⟨#Hpub, #Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hhk, #HbS, #Hcap, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b Pr $$ HbS
  iunfold backend.isBackendS at HbS
  icases HbS with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  iunfold backend.hooksAt at Hhk
  unfold backend.commitReqD
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReqD_of_hooksReq_persist γ P _ _ _ b t _ _ (freezeYOpt γA qo s) _
  isplitr
  · iintro !> %st ⟨Hl, Hpk, Hfz⟩
    iunfold batchLockInv at Hpk
    icases Hpk with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
    rw [freezeYOpt_eq_Q] at *
    iunfold freezeYQ at Hfz
    icases Hfz with ⟨Hst, Hmt4, Hfzt, Hcur⟩
    icombine Hmt Hmt4 gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    icases freshRtMeta_agree_read_pub cl r lw γA.ph γ hP b st mm Ir Q $$ [$Hpub $Hl $HTM] with ⟨Hl, HTM, %Hm⟩
    imodintro
    iframe Hl
    isplitl [Hmt HTM Htok Hreg Hterm]
    · iunfold batchLockInv; iexists mm; iframe
    iunfold freezeYQ
    iframe Hst Hmt4 Hfzt Hcur
    ipureintro
    refine ⟨mm.2, ?_⟩
    rw [← hmm]
    exact Hm
  iapply hooksReq_backendHooksR hOn γ P W _ b t bh _ lgh hH _ _ Pr Hk Hk
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  isplitr
  · iapply ci_saveFreezeReq_freshRt_pub (Rw := Rw) cl r lw CIP hCP hSave hPut hUR hID hName hSafe
      γA ci γ P W _ b t hP hH s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pr := Pr) (Hs := Hk) (qo := qo)
    iframe #
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨-, #Hlast⟩
  iexact Hlast

end freeze_fresh

end laws
end Skel
end etcd_dist
end EtcdGrove
end Perennial

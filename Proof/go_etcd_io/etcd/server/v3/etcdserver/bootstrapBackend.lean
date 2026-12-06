/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackend.lean`: `bootstrapBackend(cfg, haveWAL)`
(`bootstrap.go:259-309` at the etcd pin `edc800c6f`), over its callees' specs, by cases on `haveWAL`: the first
start (claim #34, stage 4, 2026-11-23, `notes/bootstrap-proof-plan.md` §7.3-7.4) and the restart (bootstrap
restart S4-A, 2026-12-02, `notes/bootstrap-restart-s4a.md`, "The canonical `bootstrapBackend`": the load's supply
from `boot_mint`, `recoverSnapshot` with the held resource `Rh`, the deferred `Close` on the error paths with the
open token gathered whole). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.NewConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendHooks
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.CreateMetaBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.Validate
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- (bootstrap restart S6, 2026-12-03, the fold of P1: `notes/bootstrap-restart-s6.md`) **`bootstrapBackend`'s restart
arm at every files form** (`bootstrapBackend.specRestartAt nt Fw Ph Tk`), over `recoverSnapshot` at that form
(`recoverSnapshot.specAt nt Fw Ph Tk`): the first start's steps up to the load, then `recoverSnapshot`, whose
revival (the files torn, `nt` false) takes the `.snap.db` with the caller's take wand and makes the new backend's
names at its meta keys; then `Size`, `Validate` and, on an error, the deferred `Close`. Its instances:
`bootstrapBackend.spec`'s restart arm (`wp_proof`, at the files not torn) and `bootstrapBackend.wp_proofRestartT`
(the crash contract's files, maybe torn). -/
theorem bootstrapBackend.wp_proofRestartAt (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.law (GF := GF))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hRS : recoverSnapshot.specAt (GF := GF) (hG := hG) nt Fw Ph Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) nt Fw Ph Tk := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir hdd hcfg hN hdbo hnt
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, #Hph, HRk, Htw, HLB,
    HIr⟩
  obtain ⟨hadir, hadne, hia, hca, hpf, hsok, hm0, hms, hDs⟩ := hprem
  -- (d6 §13.10) the caller's row for the backend `bootstrapBackend` ends with: the first open's when it is kept
  -- (`Ir0`), the recovery's when the backend is behind the snapshot (`IrN`)
  obtain ⟨Ir0, IrN, hIr0, hIrN, hIr0t, hIrNt⟩ : ∃ Ir0 IrN : backend.BNames → IProp GF,
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = Ir) ∧ (uint.Z m0.1 < uint.Z σ.base.index' → IrN = Ir) ∧
      (uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = fun _ => iprop(True)) ∧
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → IrN = fun _ => iprop(True)) := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · exact ⟨fun _ => iprop(True), Ir, fun h' => absurd h h', fun _ => rfl, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨Ir, fun _ => iprop(True), fun _ => rfl, fun h' => absurd h' h, fun h' => absurd h' h, fun _ => rfl⟩
  ihave ⟨HIr0, HIrN⟩ : iprop((∀ γB : backend.BNames, Ir0 γB) ∗ (∀ γB : backend.BNames, IrN γB)) $$ [HIr]
  · by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hIr0t h, hIrN h]
      iframe HIr
      iintro %_; itrivial
    · rw [hIr0 h, hIrNt h]
      iframe HIr
      iintro %_; itrivial
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  -- `fileutil.Exist(cfg.BackendPath())`: `beExist`, false only on no file (the empty data)
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply (hExH (config.backendPathOf cfg.DataDir') D) $$ [$Hfupkg $Hfile] as %beE ⟨Hfile, %hbeE⟩
  (try wp_auto)
  -- `cindex.NewConsistentIndex(nil)`
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  -- `storage.NewBackendHooks(cfg.Logger, ci)`
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  -- the apply protocol's names: a placeholder current backend (never opened, index `0`), and the boot
  -- backend's physical names `π0` at the image's meta keys `m0`, announced at the open (`snap_create`),
  -- made current by `ci.SetBackend` (a boot swap)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  imod (ghostVar_alloc (GF := GF) m0.1) with ⟨%γmtB, HmtB⟩
  icases ghostVar_halves γmtB _ $$ HmtB with ⟨HmtBa, HmtBb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmtB, γwr0, γpd0, m0, γmtB, γmtB, γmtB, metaRaftTermOf D⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HmS := bootstrapBackend.metaSnap.rows hMS cl γ0 Lk $$ Hinv
  have hr0 : metaRaftTermOf D = π0.rk0 := rfl
  ihave Hcreate := snap_create (Rw := TRow.triv) cl γ0 π0 (bootP (storage.openLimit cfg)) D
    (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir0) $$ HmS Hpr0 Hinv Hpd0 HmtBa HlateW HIr0
  ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir0)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
  -- `storage.OpenBackend(cfg, beHooks)`: the image's file (or the empty one)
  wp_apply (storage.OpenBackend.spec_plain hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB)))
      (snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) Ir0)) $$ [Hfile Hcreate]
    as %b %γB ⟨Hnew, #HhkAt, #Hbfile, Hpath, -⟩
  · iframe Hfile
    iunfold storage.openPre
    iframe Hfg Hhooks Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, hWf, rfl, hdd⟩
    iapply storage.freshK_plain $$ Hcreate
  (try wp_auto)
  iunfold backend.newPostK at Hnew
  iunfold backend.newPostKM at Hnew
  icases Hnew with ⟨#HnB, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok⟩
  iunfold snapOpenK at HnK
  icases HnK with ⟨HnCls, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
  -- `ci.SetBackend(be)`: a boot swap to the boot backend's names (the placeholder made dead)
  let π' := futPhys π0 γB
  have hok : stOk (γ0.withPh π') ⟨W64 0, m0.1, W64 0, false⟩ := by
    refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
  have hle : uint.Z (ciEff γ0 (W64 0)) ≤ uint.Z π'.m0.1 := by
    simp only [ciEff, ↓reduceIte, hγm0]; word
  wp_apply (wp_ci_swapBoot hSB γ0 cil ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, m0.1, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl hok hle (Lk := Lk))
    $$ [Hst Hown Hrt0 HmtBb Hwr0 Htcf Hbtok HmtP] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0⟩
  · iframe HisCI0 Hinv Hst Hown Hrt0 Hwr0 Htcf Hidxf Hbtok HmtP
    iexact HmtBb
  (try wp_auto)
  let γA := γ0.withPh π'
  ihave #HinvA : inv applyN (consInv (GF := GF) γA TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) γA TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
  ihave #HisCIA : isCI cil γA.ci (srvCIP cl γA.reg γA.dn) $$ []
  · iexact HisCI0
  -- (S4-A) the boot backend's opened index minted as the boot's index: the load's supply
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  rw [show bootTok (GF := GF) γ0 = bootTok γA from rfl]
  imod boot_mint (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi⟩
  ihave Hst : applyThread (GF := GF) γA ⟨W64 0, m0.1, W64 0, false⟩ $$ [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  ihave #Hsup : iprop(⌜γA.m0.1 = W64 0⌝ ∨ □ srvCIP (GF := GF) cl γ0.reg γ0.dn γA.m0.1 γA.m0.2 (W64 0)) $$ []
  · icases Hpr0 with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; imodintro
      iunfold srvCIP
      iframe h
      iright; iexact Hbi
  -- the boot backend's payment rights, back from the futures
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  -- `schema.CreateMetaBucket(be.BatchTx())`
  wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  -- `if cfg.BootstrapDefragThresholdMegabytes != 0`: not taken (`bootCfgOk`)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  -- `ci.ConsistentIndex()` for the log line: the opened index `m0.1`, loaded at raft term `0` (the supply)
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  wp_apply (wp_ci_getAt (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) γA cil γB
      (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, m0.1, W64 0, false⟩ rfl (Lk := Lk) (M := bootTok γA)
      (hM := lkMoveK_boot γA Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · iexact HinvA
    icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded γA ⟨W64 0, m0.1, W64 0, false⟩ = ⟨m0.1, m0.1, W64 0, false⟩ := by
    simp [stLoaded, γA, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  -- `if haveWAL`: taken
  -- the recovery's physical names for the snapshot's backend, at its meta keys `ms`, and its store's
  -- registration
  imod (ghostVar_alloc (GF := GF) ms.1) with ⟨%γmtN, HmtN⟩
  icases ghostVar_halves γmtN _ $$ HmtN with ⟨HmtNa, HmtNb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrN, HwrN⟩
  imod (token_alloc (GF := GF)) with ⟨%γpdN, HpdN⟩
  imod hWA with ⟨%gx2, HwReg2, HlateW2⟩
  let πN : ApplyPhys := ⟨γmtN, γwrN, γpdN, ms, γmtN, γmtN, γmtN, metaRaftTermOf Ds⟩
  ihave #HmSA := bootstrapBackend.metaSnap.rows hMS cl γA Lk $$ HinvA
  ihave #HhooksN := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πN cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx2) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := IrN)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
  have hws : bootWinSt γA ⟨m0.1, m0.1, W64 0, false⟩ := ⟨rfl, Or.inr rfl⟩
  have hbe : beE = false → γA.m0.1 = W64 0 := by
    intro h
    have hD := hbeE h
    have h1 := hm0.1
    rw [hD] at h1
    show m0.1 = W64 0
    rcases Classical.em (m0.1 = W64 0) with h0 | hne
    · exact h0
    · unfold encMeta at h1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at h1
      simp [backend.dget] at h1
  -- (S6) the files maybe torn (`nt` false): a backend file, so `beExist`
  have hbeT : nt = false → beE = true := by
    intro h
    cases beE
    · exact absurd (hbeE rfl) (hnt h).1
    · rfl
  -- the reader slot lent to `recoverSnapshot` when `beExist`, else held with the rest
  ihave ⟨HslE, HslN⟩ : iprop((if beE then iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
        bootMetaAt γA γB (bootP (storage.openLimit cfg)) b (rsbBe b)) else iprop(True)) ∗
      (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b)) $$ [Hsl]
  · cases beE
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hsl
    · simp only [↓reduceIte]
      iframe Hsl
      iunfold bootMetaAt
      isplitr
      · ipureintro; exact Hbq
      iexact Hmeta
  wp_apply (hRS cfg b bh cil beE a id cid σ Hs qp (srvCIP cl γ0.reg γ0.dn) γA ⟨m0.1, m0.1, W64 0, false⟩
      (W64 0) γB (bootP (storage.openLimit cfg)) (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) iprop(True) iprop(True) none
      cl πN (bootP (storage.openLimit cfg)) Ds (fun _ => mvcc.api.mvccW gx2) γB.db R' Rk
      iprop((⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
        backend.bOpen γB (1 : Qp).half ∗
        backend.rdOpenRest γB ∗
        backend.bPath γB.db (config.backendPathOf cfg.DataDir') ∗
        ghostVar γmtN (1 : Qp).half ms.1 ∗ ghostVar γmtN (1 : Qp).half ms.1 ∗
        dghostVar γwrN (DFrac.own 1) false ∗ token γpdN ∗ mvcc.api.mvccW gx2 ∗
        (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b) ∗
        (∀ γB' : backend.BNames, IrN γB') ∗ Rk) (Lk := Lk) (Ir := IrN)
      hdd hadir hadne hia hca hpf hws hbe hsok (fun h => ⟨hbeT h, hadir.trans (hnt h).2.1, (hnt h).2.2⟩) hms)
    $$ [Harea Hfiles Hst Hown Hrt Hbtok HslE HRS Hoh Hop Hos Hpath HmtNa HmtNb HwrN HpdN HlateW2 HslN HIrN HRk Htw]
    as %sn %be' %err' ⟨Harea, Hbtok, Hr⟩
  · iframe Harea Hfiles Hst Hown Hrt Hbtok HslE HisCI0 HinvA Hzlg
    ihave HoR : backend.rdOpenRest (GF := GF) γB $$ [Hop Hos]
    · iunfold backend.rdOpenRest; iframe Hop Hos
    iframe HRS Hoh HoR Hpath HmtNa HmtNb HwrN HpdN HlateW2 HslN HIrN HRk
    isplitr
    · iintro !> Hbl
      iunfold batchLockInv at Hbl
      icases Hbl with ⟨%mm, Hm, -⟩
      iexists _; iexact Hm
    isplitr
    · iexact Hsup
    isplitr
    · iintro %hlt Hsl' ⟨HRS, Hoh, HoR, Hpath, HmtNa, HmtNb, HwrN, HpdN, HlateW2, Hsl'', HIrN, HRk⟩ %md %hmd
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
        · simp only [↓reduceIte]; iexact Hsl'
      iunfold metaSlot at Hslot
      icases Hslot with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ihave Hheld := HRS $$ %hlt'
      ihave #HprN := HRSp $$ %hlt'
      ihave HcreateN := snap_create (Rw := TRow.triv) cl γA πN (bootP (storage.openLimit cfg)) Ds
        (mvcc.api.mvccW gx2) (hDs hlt') rfl hciK (Lk := Lk) (Ir := IrN) $$ HmSA HprN HinvA HpdN HmtNa HlateW2 HIrN
      ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
      ihave HoP : storage.openPre (GF := GF) cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) Ds
          (fun _ => mvcc.api.mvccW gx2)
          (fun γB' => batchLockInv (γA.withPh (futPhys πN γB'))
            (metaTMR cl (futPhys πN γB') γB' (bootP (storage.openLimit cfg)) (IrN γB')))
          (snapOpenK cl γA πN (bootP (storage.openLimit cfg)) IrN) .plain $$ [HcreateN]
      · iunfold storage.openPre
        iframe Hfg HhooksN Hvoff Hzlg
        isplitr
        · ipureintro; exact ⟨hdbo, hcfg.1, hWf, rfl, hdd⟩
        iapply storage.freshK_plain $$ HcreateN
      ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πN.m0.1 -∗
          ⌜πN.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πN.m0.1 πN.m0.2 (W64 0))) $$ []
      · iintro !> #Hb
        icases HprN with (%h | #h)
        · ileft; ipureintro; exact h
        · iright; imodintro
          iunfold srvCIP
          iframe h
          iright; iexact Hb
      iunfold recSnapPre
      iunfold rsbRecPre
      rw [hmd]
      iframe HnB HnSC Hop1 Hheld Hpath HmtNb HwrN Hcr HoP Hsp HRk
    -- (S6) the torn law's input
    isplitr
    · iintro !>
      iexact Hph
    -- (S6) the revival: the `.snap.db` of index `p.1` taken (the caller's take, from the token `Tk p.1`), the new
    -- backend's names at its meta keys
    iintro %p %md %hmd Hsv ⟨-, Hoh, HoR, Hpath, -, -, -, -, -, Hsl'', -, HRk⟩ Hlc Hnc
    obtain ⟨hmdI, hltm, hltb⟩ := hmd
    have hltm' : uint.Z m0.1 < uint.Z p.1 := hltm
    have hjj : uint.Z m0.1 < uint.Z p.1 ∧ uint.Z σ.base.index' < uint.Z p.1 := ⟨hltm', hltb⟩
    ihave Htk := Htw $$ %p.1 %hjj Hsv HRk Hlc Hnc
    imod Htk with ⟨Hnc, %Dj, %Rj, Hheld, %hmJ, #HprJ⟩
    imod (ghostVar_alloc (GF := GF) p.1) with ⟨%γmtJ, HmtJ⟩
    icases ghostVar_halves γmtJ _ $$ HmtJ with ⟨HmtJa, HmtJb⟩
    imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrJ, HwrJ⟩
    imod (token_alloc (GF := GF)) with ⟨%γpdJ, HpdJ⟩
    imod hWA with ⟨%gx3, -, HlateW3⟩
    let πJ : ApplyPhys := ⟨γmtJ, γwrJ, γpdJ, (p.1, metaTermOf Dj), γmtJ, γmtJ, γmtJ, metaRaftTermOf Dj⟩
    ihave #HhooksJ := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πJ cil
      (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx3) bh cfg.Logger' hciK hhP (Lk := Lk)
      $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
    ihave #HprJ' : iprop(⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl πJ.m0.1 πJ.m0.2) $$ []
    · iexact HprJ
    imodintro
    iframe Hnc
    iexists πJ, Dj, (fun _ => mvcc.api.mvccW gx3), γB.db, Rj, iprop(True)
    isplitr
    · ipureintro; rfl
    iintro Hsl'
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
      · simp only [↓reduceIte]; iexact Hsl'
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave HcreateJ := snap_create (Rw := TRow.triv) cl γA πJ (bootP (storage.openLimit cfg)) Dj
      (mvcc.api.mvccW gx3) hmJ rfl hciK (Lk := Lk) $$ HmSA HprJ' HinvA HpdJ HmtJa HlateW3 []
    · iintro %_; itrivial
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
    ihave HoP : storage.openPre (GF := GF) cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) Dj
        (fun _ => mvcc.api.mvccW gx3)
        (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
          (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg))))
        (snapOpenK cl γA πJ (bootP (storage.openLimit cfg))) .plain $$ [HcreateJ]
    · iunfold storage.openPre
      iframe Hfg HhooksJ Hvoff Hzlg
      isplitr
      · ipureintro; exact ⟨hdbo, hcfg.1, hWf, rfl, hdd⟩
      iapply storage.freshK_plain $$ HcreateJ
    ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πJ.m0.1 -∗
        ⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πJ.m0.1 πJ.m0.2 (W64 0))) $$ []
    · iintro !> #Hb
      icases HprJ' with (%h | #h)
      · ileft; ipureintro; exact h
      · iright; imodintro
        iunfold srvCIP
        iframe h
        iright; iexact Hb
    iunfold recSnapPre
    iunfold rsbRecPre
    rw [hmdI]
    iframe HnB HnSC Hop1 Hheld Hpath HmtJb HwrJ Hcr HoP Hsp
  (try wp_auto)
  icases Hr with (⟨⟨%Herr, %Hsn, %Hbe'⟩, -, Hst, Hown, Hrt, HslE, HRh, -⟩ | ⟨%Herr, Hfiles, Hsn, Hr⟩ |
    Hto)
  · subst Hbe'
    obtain ⟨ei, rfl⟩ : ∃ ei, err' = GoInterface.ok ei := by
      cases err' with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    -- the deferred `be.Close()` (gap 4): the open token gathered back whole
    icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, HslN, -, -⟩
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
      · simp only [↓reduceIte]; iexact HslE
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
    wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b iprop(True) iprop(True) none)
      $$ [Hop1] as %ec -
    · iframe HnB HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro
    intro h; cases h
  · subst Herr
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ | Hr)
    · subst Hbe'
      obtain rfl := hIr0 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)
      imod boot_end (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok with #HbtEnd
      icases HRh with ⟨HRS, Hoh, HoR, Hpath, -, -, -, -, -, HslN, -, HRk⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · (try wp_auto)
        -- the post, at `γA`, the opened backend
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsR
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (iExactEq Hmeta; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HwbL HoAB]
        · iunfold bootBackendNew
          iunfold backend.newPostK
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok
          iunfold bootLeft
          iframe HwbL HoAB
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        iframe HRS
        ipureintro
        exact ⟨hle, rfl, rfl⟩
      · -- `beExist`
        -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
        wp_apply (hSize γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s1 -
        wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
        -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
        ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
        · iexact Hst
        ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iexact Hmeta
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          -- the error: logged, returned, the deferred `be.Close()`
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
          · iframe Hos HoM
          ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
          · iframe Hoh Hop Hos
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg)) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
          wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b iprop(True) iprop(True) none) $$ [Hop1] as %ec2 -
          · iframe HnB HnSC Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        -- the post, at `γA`, the opened backend
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsR
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (iExactEq Hmeta; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HwbL HoAB]
        · iunfold bootBackendNew
          iunfold backend.newPostK
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok
          iunfold bootLeft
          iframe HwbL HoAB
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        iframe HRS
        ipureintro
        exact ⟨hle, rfl, rfl⟩
    · icases Hr with ⟨%hlt, -, HRk, -, %b2, %γB2, %Hbe', Hst, #Hregd, Hown, Hrt, HrN, #HhkN, HpathN, HR',
        #HbfN, Hren⟩
      subst Hbe'
      obtain rfl := hIrN (by exact hlt)
      let γA2 := γA.withPh (futPhys πN γB2)
      ihave #HinvA2 : inv applyN (consInv (GF := GF) γA2 TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) γA2 TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      ihave #HmSA2 := bootstrapBackend.metaSnap.rows hMS cl γA2 Lk $$ HinvA2
      -- the load's supply at the snapshot's index: its pair (`HRSp`) and the boot index, minted before the
      -- boot ends
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok γA2 from rfl]
      imod boot_mint (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi2⟩
      imod boot_end (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok with #HbtEnd2
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ihave #HprN := HRSp $$ %hlt'
      ihave #Hsup2 : iprop(⌜(if beE then ms.1 else W64 0) = γA2.m0.1 ∨ (if beE then ms.1 else W64 0) = W64 0⌝ ∗
          ciLoadSup (GF := GF) cl γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩) $$ []
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · ipureintro; simp
          iunfold ciLoadSup
          icases HprN with (%h | #h)
          · ileft; ipureintro
            show (stLoaded γA2 ⟨W64 0, ms.1, W64 0, false⟩ = ⟨W64 0, ms.1, W64 0, false⟩)
            simp [stLoaded]; exact h
          · iright; imodintro; iframe h; iexact Hbi2
        · simp only [↓reduceIte]
          isplitr
          · ipureintro; left; rfl
          iapply ciLoadSup_of_loaded
          simp [stLoaded, γA2, πN]
      ihave Hst : applyThread (GF := GF) γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩ $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      -- the snapshot's backend: the constructor's post and its payment rights
      iunfold recSnapNew at HrN
      icases HrN with ⟨HrN, #HbmN⟩
      iunfold backend.newPostK at HrN
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnB2, #HnSC2, ⟨Ho2, Hwb2a⟩, HnV2, HnH2, HnRB2, HnRd2, HnDl2, HnFk2, HnSr2, HnTok2⟩
      icases toks_take γB2.wb backend.wbInit (N + 7) (by omega) $$ Hwb2a with ⟨Hwb2a, HwbL2⟩
      icases toks_take γB2.wb _ 1 (by omega) $$ Hwb2a with ⟨-, Hwb1N⟩
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨HnRd2, HrdM⟩
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdM HoM]
      · iunfold metaSlot; iframe HrdM HoM
      wp_if_destruct
      · (try wp_auto)
        -- the post, at `γA2`, the snapshot's backend
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hDs hlt, rfl⟩
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsR
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; first | exact hk | simp
            iexact Hls
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        isplitl [HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HwbL2 HoAB]
        · iunfold bootBackendNew
          iunfold backend.newPostK
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2
          iunfold bootLeft
          iframe HwbL2 HoAB
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        ipureintro
        exact ⟨hlt, rfl, rfl⟩
      · -- `beExist`
        -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
        wp_apply (hSize γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2) $$ [$Hbpkg $HnB2] as %s1 -
        wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2) $$ [$Hbpkg $HnB2] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
        -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
        ihave Hst : applyThread (GF := GF) (γA2) ⟨ms.1, γA2.m0.1, W64 0, false⟩ $$ [Hst]
        · iexact Hst
        ihave #HmV := bootMetaAt_gate (γA2) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨ms.1, γA2.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp [γA2, πN] | simp [γA2, πN, futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvA2 []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iunfold bootMetaAt at HbmN
          icases HbmN with ⟨-, #HbmN⟩
          iexact HbmN
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA2.m0)
            iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread γA2 ⟨ms.1, γA2.m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          -- the error: logged, returned, the deferred `be.Close()`
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot2
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
          · iframe Hos2 HoM
          ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
          · iframe Hoh2 Hop2 Hos2
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg)) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2
          wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2 iprop(True) iprop(True) none) $$ [Hop1] as %ec2 -
          · iframe HnB2 HnSC2 Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        -- the post, at `γA2`, the snapshot's backend
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hDs hlt, rfl⟩
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsR
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; exact hk
            iexact Hls
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        isplitl [HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HwbL2 HoAB]
        · iunfold bootBackendNew
          iunfold backend.newPostK
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2
          iunfold bootLeft
          iframe HwbL2 HoAB
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        ipureintro
        exact ⟨hlt, rfl, rfl⟩
  · -- (S6) the files torn: the snapshot at a pair `p` above the files' base index (`nt` false: a backend file)
    icases Hto with ⟨%Herr, Hft, %p, %hpb, Hsn, Hr⟩
    obtain ⟨Herr, hntF⟩ := Herr
    subst Herr
    have hbeT := hbeT hntF
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ |
      ⟨%hlt, %π1, %D1, %W1, %γd1, %R1, %K1, %hπ1, -, -, -, %b2, %γB2, %Hbe', Hst, -, Hown, Hrt, HrN, -, -, -, -, -⟩)
    · -- the skip: the opened backend kept
      subst Hbe'
      icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, HslN, -, -⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · exfalso; simp at hbeT
      -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
      wp_apply (hSize γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s1 -
      wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
      -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
      ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
      · iexact Hst
      ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
      · iunfold bootMetaAt
        isplitr
        · ipureintro; rfl
        iexact Hmeta
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
          iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
      · iapply pureMeta_viewOpen
      iunfold metaSlot at Hslot
      icases Hslot with ⟨HrdV, HoV⟩
      (try wp_auto)
      cases ev with
      | ok ei =>
        -- the error: logged, returned, the deferred `be.Close()`
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoV]
        · iframe Hos HoV
        ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg)) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
        wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b iprop(True) iprop(True) none) $$ [Hop1] as %ec2 -
        · iframe HnB HnSC Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro
        intro h; cases h
      | nil =>
      (try wp_auto)
      iapply HΦ
      iright; iright
      iframe Harea Hft
      isplitr
      · ipureintro; exact ⟨rfl, hntF⟩
      iexists _, p
      iframe «$r0»
      isplitr
      · ipureintro; exact hpb
      iexact Hsn
    · -- the recovery at `p`: the revival's backend
      subst Hbe'
      iunfold recSnapNew at HrN
      icases HrN with ⟨HrN, #HbmN⟩
      iunfold backend.newPostK at HrN
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnB2, #HnSC2, ⟨Ho2, -⟩, -, -, -, HnRd2, -, -, -, -⟩
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨-, HrdV⟩
      wp_if_destruct
      · exfalso; simp at hbeT
      -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
      wp_apply (hSize γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2) $$ [$Hbpkg $HnB2] as %s1 -
      wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2) $$ [$Hbpkg $HnB2] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
      -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
      ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ $$ [Hst]
      · iexact Hst
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdV HoM]
      · iunfold metaSlot; iframe HrdV HoM
      ihave #HinvB2 : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]
        iexact Hinv
      ihave #HmV := bootMetaAt_gate (γA.withPh (futPhys π1 γB2)) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp | simp [futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvB2 []
      · iunfold bootMetaAt
        isplitr
        · ipureintro; rfl
        iunfold bootMetaAt at HbmN
        icases HbmN with ⟨-, #HbmN⟩
        iexact HbmN
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γA.withPh (futPhys π1 γB2)).m0)
          iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
      · iapply pureMeta_viewOpen
      iunfold metaSlot at Hslot2
      icases Hslot2 with ⟨HrdV, HoM⟩
      (try wp_auto)
      cases ev with
      | ok ei =>
        -- the error: logged, returned, the deferred `be.Close()`
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg)) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2
        wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2 iprop(True) iprop(True) none) $$ [Hop1] as %ec2 -
        · iframe HnB2 HnSC2 Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro
        intro h; cases h
      | nil =>
      (try wp_auto)
      iapply HΦ
      iright; iright
      iframe Harea Hft
      isplitr
      · ipureintro; exact ⟨rfl, hntF⟩
      iexists _, p
      iframe «$r0»
      isplitr
      · ipureintro; exact hpb
      iexact Hsn

/-! ### `wp_proofRestartAtM`'s helpers (B4-R R4, 2026-12-06) -/

/-- The open's output after the stop `Qc ⇒ Qs` (the crash mode's frame; plain mode has none). -/
theorem openOutM_stop {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qc Qs : IProp GF} {md : BMode HasLC.hasLC GF} :
    ⊢ □ (Qc -∗ |NC={⊤}=> Qs) -∗ storage.openOutM path γ P W Pk nf Qc md -∗
      |NC={⊤}=> storage.openOutM path γ P W Pk nf Qs md := by
  cases md with
  | plain =>
    simp only [storage.openOutM]
    iintro - H Hnc
    imodintro
    iframe
  | crash i0 KB IC gic γt h1 h2 =>
    simp only [storage.openOutM]
    iintro #Hs ⟨Hi, HQ, Hf⟩ Hnc
    imod Hs $$ HQ Hnc with ⟨Hnc, HQ⟩
    imodintro
    iframe

/-- The open's output at other names' functions that agree at its names. -/
theorem openOutM_congr {path : GoString} {γ γ' : BNames} {P P' : BParams} {W W' Pk Pk' : BNames → IProp GF}
    {nf : Bool} {Qc : IProp GF} {md : BMode HasLC.hasLC GF} (hγ : γ = γ') (hP : P = P') (hW : W γ = W' γ')
    (hPk : Pk γ = Pk' γ') :
    ⊢ storage.openOutM path γ P W Pk nf Qc md -∗ storage.openOutM path γ' P' W' Pk' nf Qc md := by
  subst hγ hP
  cases md with
  | plain =>
    simp only [storage.openOutM]
    iintro H
    iexact H
  | crash i0 KB IC gic γt h1 h2 =>
    simp only [storage.openOutM]
    rw [hW, hPk]
    iintro H
    iexact H

/-- The first open's output at `Qx` (the stopped frame `Qs` on the recovery branch `rec`, `Qc0` else). -/
theorem openOutM_toQx {r : Prop} {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF}
    {nf : Bool} {Qx Qs Qc0 : IProp GF} {md : BMode HasLC.hasLC GF} (h1 : r → Qx = Qs) (h2 : ¬ r → Qx = Qc0) :
    ⊢ □ (Qc0 -∗ |NC={⊤}=> Qs) -∗ storage.openOutM path γ P W Pk nf Qc0 md -∗
      |NC={⊤}=> storage.openOutM path γ P W Pk nf Qx md := by
  by_cases h : r
  · rw [h1 h]; exact openOutM_stop
  · rw [h2 h]
    iintro - H Hnc
    imodintro
    iframe

/-- The first open's output at `Qs` from its output at `Qx` (the stop run on the kept branch). -/
theorem openOutM_toQs {r : Prop} {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF}
    {nf : Bool} {Qx Qs Qc0 : IProp GF} {md : BMode HasLC.hasLC GF} (h1 : r → Qx = Qs) (h2 : ¬ r → Qx = Qc0) :
    ⊢ □ (Qc0 -∗ |NC={⊤}=> Qs) -∗ storage.openOutM path γ P W Pk nf Qx md -∗
      |NC={⊤}=> storage.openOutM path γ P W Pk nf Qs md := by
  by_cases h : r
  · rw [h1 h]
    iintro - H Hnc
    imodintro
    iframe
  · rw [h2 h]; exact openOutM_stop

instance bootIcLaw_persistent (cl : Cluster) (P : BParams) (md : BMode HasLC.hasLC GF) :
    Persistent (bootIcLaw (GF := GF) cl P md) := by
  unfold bootIcLaw; infer_instance

/-- `openPre`'s fresh-names update in the mode `md`, from the plain one and the certificate law `bootIcLaw … md` at
the arm's names. -/
theorem bootIcLaw_fresh (cl : Cluster) (P : BParams) (md : BMode HasLC.hasLC GF) (D : Data) (γA : ApplyNames)
    (π : ApplyPhys) (gx : GName) (Ir' : BNames → IProp GF) (K : BNames → IProp GF) :
    ⊢ bootIcLaw cl P md -∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ mvcc.api.mvccW gx ∗
        batchLockInv (γA.withPh (futPhys π γ)) (metaTMR cl (futPhys π γ) γ P (Ir' γ)) ∗ K γ) -∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ mvcc.api.mvccW gx ∗
        batchLockInv (γA.withPh (futPhys π γ)) (metaTMR cl (futPhys π γ) γ P (Ir' γ)) ∗ K γ ∗
        kbIcM P (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir' γB))) md γ) := by
  iintro #Hl Hmk %γ Hin
  imod Hmk $$ %γ Hin with ⟨HW, HPk, HK⟩
  imodintro
  iframe HW HPk HK
  iunfold bootIcLaw at Hl
  iapply Hl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- (B4-R R4, 2026-12-06, ledger "`bootstrapBackend.specRestartAtM`") **`bootstrapBackend`'s restart arm with the
backend's opens in any mode** (`bootstrapBackend.specRestartAtM nt Fw Ph Tk`), over `recoverSnapshot.specAtM`:
`wp_proofRestartAt`'s steps, with the file input `Fx` (its `Exist` the spec's premise), the first open in the mode
`md0` (`newFileM` from `Fx`, `openPre`'s update with the certificate law `bootIcLaw … md0`), the stop run before
`recoverSnapshot` on the recovery branch (the open's output at `Qs`), the recovery's and the revival's bundles from the
caller's laws (`bkRecParts`), and the posts at the open's output (`bootBackendRowsRX`, `bootBackendNewM`). -/
theorem bootstrapBackend.wp_proofRestartAtM (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.law (GF := GF))
    (hRS : recoverSnapshot.specAtM (GF := GF) (hG := hG) nt Fw Ph Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt Fw Ph Tk := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Fx md0 Qc0 Qs Kp c2 s2 bmJ QcJ QrJ hdd hcfg hN hdbo hnt
    hfr hExH
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, #Htp, %hprem, Hfile, HnewF, #HicL0, #HicLJ, #Hstop, HKp, #HrecL, #Hpr0, Hfiles,
    Harea, HRS, #HRSp, #Hph, HRk, Htw, HLB, HIr⟩
  obtain ⟨hadir, hadne, hia, hca, hpf, hsok, hm0, hms, hDs⟩ := hprem
  -- (d6 §13.10) the caller's row for the backend `bootstrapBackend` ends with: the first open's when it is kept
  -- (`Ir0`), the recovery's when the backend is behind the snapshot (`IrN`)
  obtain ⟨Ir0, IrN, hIr0, hIrN, hIr0t, hIrNt⟩ : ∃ Ir0 IrN : backend.BNames → IProp GF,
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = Ir) ∧ (uint.Z m0.1 < uint.Z σ.base.index' → IrN = Ir) ∧
      (uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = fun _ => iprop(True)) ∧
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → IrN = fun _ => iprop(True)) := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · exact ⟨fun _ => iprop(True), Ir, fun h' => absurd h h', fun _ => rfl, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨Ir, fun _ => iprop(True), fun _ => rfl, fun h' => absurd h' h, fun h' => absurd h' h, fun _ => rfl⟩
  ihave ⟨HIr0, HIrN⟩ : iprop((∀ γB : backend.BNames, Ir0 γB) ∗ (∀ γB : backend.BNames, IrN γB)) $$ [HIr]
  · by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hIr0t h, hIrN h]
      iframe HIr
      iintro %_; itrivial
    · rw [hIr0 h, hIrNt h]
      iframe HIr
      iintro %_; itrivial
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  -- `fileutil.Exist(cfg.BackendPath())`: `beExist`, false only on no file (the empty data)
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hExH $$ [$Hfupkg $Hfile] as %beE ⟨Hfile, %hbeE⟩
  (try wp_auto)
  -- `cindex.NewConsistentIndex(nil)`
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  -- `storage.NewBackendHooks(cfg.Logger, ci)`
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  -- the apply protocol's names: a placeholder current backend (never opened, index `0`), and the boot
  -- backend's physical names `π0` at the image's meta keys `m0`, announced at the open (`snap_create`),
  -- made current by `ci.SetBackend` (a boot swap)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  imod (ghostVar_alloc (GF := GF) m0.1) with ⟨%γmtB, HmtB⟩
  icases ghostVar_halves γmtB _ $$ HmtB with ⟨HmtBa, HmtBb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmtB, γwr0, γpd0, m0, γmtB, γmtB, γmtB, metaRaftTermOf D⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HmS := bootstrapBackend.metaSnap.rows hMS cl γ0 Lk $$ Hinv
  have hr0 : metaRaftTermOf D = π0.rk0 := rfl
  ihave Hcreate := snap_create (Rw := TRow.triv) cl γ0 π0 (bootP (storage.openLimit cfg)) D
    (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir0) $$ HmS Hpr0 Hinv Hpd0 HmtBa HlateW HIr0
  ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir0)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
  -- `storage.OpenBackend(cfg, beHooks)`: the image's file (or the empty one)
  wp_apply (hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB)))
      (snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) Ir0) md0 Qc0) $$ [Hfile HnewF Hcreate]
    as %b %γB ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfile HnewF]
    · iapply HnewF $$ Hfile
    iunfold storage.openPre
    iframe Hfg Hhooks Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, hWf, rfl, hdd⟩
    iapply (bootIcLaw_fresh cl (bootP (storage.openLimit cfg)) md0 D γ0 π0 gx Ir0
      (snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) Ir0)) $$ HicL0 Hcreate
  (try wp_auto)
  iunfold backend.newPostKM at Hnew
  icases Hnew with ⟨#HnB, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok⟩
  iunfold snapOpenK at HnK
  icases HnK with ⟨HnCls, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
  -- `ci.SetBackend(be)`: a boot swap to the boot backend's names (the placeholder made dead)
  let π' := futPhys π0 γB
  have hok : stOk (γ0.withPh π') ⟨W64 0, m0.1, W64 0, false⟩ := by
    refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
  have hle : uint.Z (ciEff γ0 (W64 0)) ≤ uint.Z π'.m0.1 := by
    simp only [ciEff, ↓reduceIte, hγm0]; word
  wp_apply (wp_ci_swapBoot hSB γ0 cil ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, m0.1, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl hok hle (Lk := Lk))
    $$ [Hst Hown Hrt0 HmtBb Hwr0 Htcf Hbtok HmtP] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0⟩
  · iframe HisCI0 Hinv Hst Hown Hrt0 Hwr0 Htcf Hidxf Hbtok HmtP
    iexact HmtBb
  (try wp_auto)
  let γA := γ0.withPh π'
  ihave #HinvA : inv applyN (consInv (GF := GF) γA TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) γA TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
  ihave #HisCIA : isCI cil γA.ci (srvCIP cl γA.reg γA.dn) $$ []
  · iexact HisCI0
  -- (S4-A) the boot backend's opened index minted as the boot's index: the load's supply
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  rw [show bootTok (GF := GF) γ0 = bootTok γA from rfl]
  imod boot_mint (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi⟩
  ihave Hst : applyThread (GF := GF) γA ⟨W64 0, m0.1, W64 0, false⟩ $$ [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  ihave #Hsup : iprop(⌜γA.m0.1 = W64 0⌝ ∨ □ srvCIP (GF := GF) cl γ0.reg γ0.dn γA.m0.1 γA.m0.2 (W64 0)) $$ []
  · icases Hpr0 with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; imodintro
      iunfold srvCIP
      iframe h
      iright; iexact Hbi
  -- the boot backend's payment rights, back from the futures
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  -- `schema.CreateMetaBucket(be.BatchTx())`
  wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  -- `if cfg.BootstrapDefragThresholdMegabytes != 0`: not taken (`bootCfgOk`)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  -- `ci.ConsistentIndex()` for the log line: the opened index `m0.1`, loaded at raft term `0` (the supply)
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  wp_apply (wp_ci_getAt (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) γA cil γB
      (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, m0.1, W64 0, false⟩ rfl (Lk := Lk) (M := bootTok γA)
      (hM := lkMoveK_boot γA Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · iexact HinvA
    icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded γA ⟨W64 0, m0.1, W64 0, false⟩ = ⟨m0.1, m0.1, W64 0, false⟩ := by
    simp [stLoaded, γA, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  -- `if haveWAL`: taken
  -- the recovery's physical names for the snapshot's backend, at its meta keys `ms`, and its store's
  -- registration
  imod (ghostVar_alloc (GF := GF) ms.1) with ⟨%γmtN, HmtN⟩
  icases ghostVar_halves γmtN _ $$ HmtN with ⟨HmtNa, HmtNb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrN, HwrN⟩
  imod (token_alloc (GF := GF)) with ⟨%γpdN, HpdN⟩
  imod hWA with ⟨%gx2, HwReg2, HlateW2⟩
  let πN : ApplyPhys := ⟨γmtN, γwrN, γpdN, ms, γmtN, γmtN, γmtN, metaRaftTermOf Ds⟩
  ihave #HmSA := bootstrapBackend.metaSnap.rows hMS cl γA Lk $$ HinvA
  ihave #HhooksN := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πN cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx2) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := IrN)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
  have hws : bootWinSt γA ⟨m0.1, m0.1, W64 0, false⟩ := ⟨rfl, Or.inr rfl⟩
  have hbe : beE = false → γA.m0.1 = W64 0 := by
    intro h
    have hD := hbeE h
    have h1 := hm0.1
    rw [hD] at h1
    show m0.1 = W64 0
    rcases Classical.em (m0.1 = W64 0) with h0 | hne
    · exact h0
    · unfold encMeta at h1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at h1
      simp [backend.dget] at h1
  -- (S6) the files maybe torn (`nt` false): a backend file, so `beExist`
  have hbeT : nt = false → beE = true := by
    intro h
    cases beE
    · exact absurd (hbeE rfl) (hnt h).1
    · rfl
  -- the reader slot lent to `recoverSnapshot` when `beExist`, else held with the rest
  ihave ⟨HslE, HslN⟩ : iprop((if beE then iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
        bootMetaAt γA γB (bootP (storage.openLimit cfg)) b (rsbBe b)) else iprop(True)) ∗
      (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b)) $$ [Hsl]
  · cases beE
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hsl
    · simp only [↓reduceIte]
      iframe Hsl
      iunfold bootMetaAt
      isplitr
      · ipureintro; exact Hbq
      iexact Hmeta
  -- the stop on the recovery branch, before `recoverSnapshot`: the open's output at `Qx` (`Qs` there, `Qc0` else)
  obtain ⟨Qx, hQx1, hQx2⟩ : ∃ Qx : IProp GF, (uint.Z m0.1 < uint.Z σ.base.index' → Qx = Qs) ∧
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → Qx = Qc0) := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · exact ⟨Qs, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨Qc0, fun h' => absurd h' h, fun _ => rfl⟩
  ihave Hpath := openOutM_toQx hQx1 hQx2 $$ Hstop Hpath
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hpath := Hpath $$ Hnc
  imod Hpath with ⟨Hnc, Hpath⟩
  imodintro
  iframe Hnc
  wp_apply (hRS cfg b bh cil beE a id cid σ Hs qp (srvCIP cl γ0.reg γ0.dn) γA ⟨m0.1, m0.1, W64 0, false⟩
      (W64 0) γB (bootP (storage.openLimit cfg)) (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) iprop(True) iprop(True) md0.tagOf
      cl πN (bootP (storage.openLimit cfg)) Ds (fun _ => mvcc.api.mvccW gx2) γB.db R' Rk
      iprop((⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
        backend.bOpen γB (1 : Qp).half ∗
        backend.rdOpenRest γB ∗
        iprop(openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB))) cfg.UnsafeNoFsync' Qx md0 ∗ Kp) ∗
        ghostVar γmtN (1 : Qp).half ms.1 ∗ ghostVar γmtN (1 : Qp).half ms.1 ∗
        dghostVar γwrN (DFrac.own 1) false ∗ token γpdN ∗ mvcc.api.mvccW gx2 ∗
        (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b) ∗
        (∀ γB' : backend.BNames, IrN γB') ∗ Rk) (Lk := Lk) (Ir := IrN)
      c2 s2 (bmJ σ.base.index' Ds) (QcJ σ.base.index') (QrJ σ.base.index' Ds) (fun p D1 => bmJ p.1 D1) (fun p => QcJ p.1)
      (fun p D1 => QrJ p.1 D1)
      hdd hadir hadne hia hca hpf hws hbe hsok (fun h => ⟨hbeT h, hadir.trans (hnt h).2.1, (hnt h).2.2⟩) hms hfr)
    $$ [Harea Hfiles Hst Hown Hrt Hbtok HslE HRS Hoh Hop Hos Hpath HKp HmtNa HmtNb HwrN HpdN HlateW2 HslN HIrN HRk Htw]
    as %sn %be' %err' ⟨Harea, Hbtok, Hr⟩
  · iframe Harea Hfiles Hst Hown Hrt Hbtok HslE HisCI0 HinvA Hzlg
    ihave HoR : backend.rdOpenRest (GF := GF) γB $$ [Hop Hos]
    · iunfold backend.rdOpenRest; iframe Hop Hos
    iframe HRS Hoh HoR Hpath HKp HmtNa HmtNb HwrN HpdN HlateW2 HslN HIrN HRk
    isplitr
    · iintro !> Hbl
      iunfold batchLockInv at Hbl
      icases Hbl with ⟨%mm, Hm, -⟩
      iexists _; iexact Hm
    isplitr
    · iexact Hsup
    isplitr
    · iintro %hlt Hsl' ⟨HRS, Hoh, HoR, Hpath, HmtNa, HmtNb, HwrN, HpdN, HlateW2, Hsl'', HIrN, HRk⟩ %md %hmd
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
        · simp only [↓reduceIte]; iexact Hsl'
      iunfold metaSlot at Hslot
      icases Hslot with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ihave Hheld := HRS $$ %hlt'
      ihave #HprN := HRSp $$ %hlt'
      ihave HcreateN := snap_create (Rw := TRow.triv) cl γA πN (bootP (storage.openLimit cfg)) Ds
        (mvcc.api.mvccW gx2) (hDs hlt') rfl hciK (Lk := Lk) (Ir := IrN) $$ HmSA HprN HinvA HpdN HmtNa HlateW2 HIrN
      ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
      ihave HoP : iprop(∀ is : Fs.Ino, storage.openPre (GF := GF) cfg (storage.hooksIface bh)
          (bootP (storage.openLimit cfg)) Ds
          (fun _ => mvcc.api.mvccW gx2)
          (fun γB' => batchLockInv (γA.withPh (futPhys πN γB'))
            (metaTMR cl (futPhys πN γB') γB' (bootP (storage.openLimit cfg)) (IrN γB')))
          (snapOpenK cl γA πN (bootP (storage.openLimit cfg)) IrN) (bmJ σ.base.index' Ds is)) $$ [HcreateN]
      · iintro %is
        iunfold storage.openPre
        iframe Hfg HhooksN Hvoff Hzlg
        isplitr
        · ipureintro; exact ⟨hdbo, hcfg.1, hWf, rfl, hdd⟩
        ihave #HicN := HicLJ $$ %σ.base.index' %Ds %is
        iapply (bootIcLaw_fresh cl (bootP (storage.openLimit cfg)) (bmJ σ.base.index' Ds is) Ds γA πN gx2 IrN
          (snapOpenK cl γA πN (bootP (storage.openLimit cfg)) IrN)) $$ HicN HcreateN
      -- the stopped open's output and `Kp` give the recovery's bundle (the caller's law)
      rw [hQx1 hlt']
      icases Hpath with ⟨Hpath, HKp⟩
      ihave Hbun := HrecL $$ %γB %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx) %(fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB)))
        %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx2)
        %(fun γB' => batchLockInv (γA.withPh (futPhys πN γB'))
            (metaTMR cl (futPhys πN γB') γB' (bootP (storage.openLimit cfg)) (IrN γB'))) %hlt' HKp Hpath
      iunfold bkRecParts at Hbun
      icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
      ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πN.m0.1 -∗
          ⌜πN.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πN.m0.1 πN.m0.2 (W64 0))) $$ []
      · iintro !> #Hb
        icases HprN with (%h | #h)
        · ileft; ipureintro; exact h
        · iright; imodintro
          iunfold srvCIP
          iframe h
          iright; iexact Hb
      iunfold recSnapPreM
      iunfold rsbRecPreM
      rw [hmd]
      iframe HnB HnSC Hop1 Hheld HmtNb HwrN Hcr HoP Hsp HRk
      iexists J
      iframe HpQ HrenS Hcont
    -- (S6) the torn law's input
    isplitr
    · iintro !>
      iexact Hph
    -- (S6) the revival: the `.snap.db` of index `p.1` taken (the caller's take, from the token `Tk p.1`), the new
    -- backend's names at its meta keys
    iintro %p %md %hmd Hsv ⟨-, Hoh, HoR, Hpath, -, -, -, -, -, Hsl'', -, HRk⟩ Hlc Hnc
    obtain ⟨hmdI, hltm, hltb⟩ := hmd
    have hltm' : uint.Z m0.1 < uint.Z p.1 := hltm
    have hjj : uint.Z m0.1 < uint.Z p.1 ∧ uint.Z σ.base.index' < uint.Z p.1 := ⟨hltm', hltb⟩
    ihave Htk := Htw $$ %p.1 %hjj Hsv HRk Hlc Hnc
    imod Htk with ⟨Hnc, %Dj, %Rj, Hheld, %hmJ, #HprJ, Hbw⟩
    -- the open's output stopped (on the kept branch the stop runs here), and the revival's bundle
    icases Hpath with ⟨Hpath, HKp⟩
    ihave Hpath := openOutM_toQs hQx1 hQx2 $$ Hstop Hpath
    ihave Hpath := Hpath $$ Hnc
    imod Hpath with ⟨Hnc, Hpath⟩
    imod (ghostVar_alloc (GF := GF) p.1) with ⟨%γmtJ, HmtJ⟩
    icases ghostVar_halves γmtJ _ $$ HmtJ with ⟨HmtJa, HmtJb⟩
    imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrJ, HwrJ⟩
    imod (token_alloc (GF := GF)) with ⟨%γpdJ, HpdJ⟩
    imod hWA with ⟨%gx3, -, HlateW3⟩
    let πJ : ApplyPhys := ⟨γmtJ, γwrJ, γpdJ, (p.1, metaTermOf Dj), γmtJ, γmtJ, γmtJ, metaRaftTermOf Dj⟩
    ihave #HhooksJ := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πJ cil
      (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx3) bh cfg.Logger' hciK hhP (Lk := Lk)
      $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
    ihave #HprJ' : iprop(⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl πJ.m0.1 πJ.m0.2) $$ []
    · iexact HprJ
    ihave Hbun := Hbw $$ %γB %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx) %(fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB)))
      %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx3)
      %(fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
          (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)))) HKp Hpath
    iunfold bkRecParts at Hbun
    icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
    imodintro
    iframe Hnc
    iexists πJ, Dj, (fun _ => mvcc.api.mvccW gx3), γB.db, Rj, iprop(True)
    isplitr
    · ipureintro; rfl
    iintro Hsl'
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
      · simp only [↓reduceIte]; iexact Hsl'
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave HcreateJ := snap_create (Rw := TRow.triv) cl γA πJ (bootP (storage.openLimit cfg)) Dj
      (mvcc.api.mvccW gx3) hmJ rfl hciK (Lk := Lk) $$ HmSA HprJ' HinvA HpdJ HmtJa HlateW3 []
    · iintro %_; itrivial
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
    ihave HoP : iprop(∀ is : Fs.Ino, storage.openPre (GF := GF) cfg (storage.hooksIface bh)
        (bootP (storage.openLimit cfg)) Dj
        (fun _ => mvcc.api.mvccW gx3)
        (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
          (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg))))
        (snapOpenK cl γA πJ (bootP (storage.openLimit cfg))) (bmJ p.1 Dj is)) $$ [HcreateJ]
    · iintro %is
      iunfold storage.openPre
      iframe Hfg HhooksJ Hvoff Hzlg
      isplitr
      · ipureintro; exact ⟨hdbo, hcfg.1, hWf, rfl, hdd⟩
      ihave #HicJ := HicLJ $$ %p.1 %Dj %is
      iapply (bootIcLaw_fresh cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj is) Dj γA πJ gx3 (fun _ => iprop(True))
        (snapOpenK cl γA πJ (bootP (storage.openLimit cfg)))) $$ HicJ HcreateJ
    ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πJ.m0.1 -∗
        ⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πJ.m0.1 πJ.m0.2 (W64 0))) $$ []
    · iintro !> #Hb
      icases HprJ' with (%h | #h)
      · ileft; ipureintro; exact h
      · iright; imodintro
        iunfold srvCIP
        iframe h
        iright; iexact Hb
    iunfold recSnapPreM
    iunfold rsbRecPreM
    rw [hmdI]
    iframe HnB HnSC Hop1 Hheld HmtJb HwrJ Hcr HoP Hsp
    iexists J
    iframe HpQ HrenS Hcont
  (try wp_auto)
  icases Hr with (⟨⟨%Herr, %Hsn, %Hbe'⟩, -, Hst, Hown, Hrt, HslE, HRh, -⟩ | ⟨%Herr, Hfiles, Hsn, Hr⟩ |
    Hto)
  · subst Hbe'
    obtain ⟨ei, rfl⟩ : ∃ ei, err' = GoInterface.ok ei := by
      cases err' with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    -- the deferred `be.Close()` (gap 4): the open token gathered back whole
    icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, HslN, -, -⟩
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
      · simp only [↓reduceIte]; iexact HslE
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
    wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b iprop(True) iprop(True) md0.tagOf)
      $$ [Hop1] as %ec -
    · iframe HnB HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro
    intro h; cases h
  · subst Herr
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ | Hr)
    · subst Hbe'
      obtain rfl := hIr0 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)
      rw [hQx2 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)]
      imod boot_end (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok with #HbtEnd
      icases HRh with ⟨HRS, Hoh, HoR, Hpath, -, -, -, -, -, HslN, -, HRk⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · (try wp_auto)
        -- the post, at `γA`, the opened backend
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        icases Hpath with ⟨Hpath, HKp⟩
        iframe HRS HKp
        isplitr
        · ipureintro
          exact ⟨hle, rfl, rfl⟩
        ihave Hpath := openOutM_congr rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir0 γB'))) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (iExactEq Hmeta; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        · iunfold bootBackendNewM
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok
          iunfold bootLeft
          iframe HwbL HoAB
      · -- `beExist`
        -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
        wp_apply (hSize γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s1 -
        wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
        -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
        ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
        · iexact Hst
        ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iexact Hmeta
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          -- the error: logged, returned, the deferred `be.Close()`
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
          · iframe Hos HoM
          ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
          · iframe Hoh Hop Hos
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg)) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
          wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b iprop(True) iprop(True) md0.tagOf) $$ [Hop1] as %ec2 -
          · iframe HnB HnSC Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        -- the post, at `γA`, the opened backend
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        icases Hpath with ⟨Hpath, HKp⟩
        iframe HRS HKp
        isplitr
        · ipureintro
          exact ⟨hle, rfl, rfl⟩
        ihave Hpath := openOutM_congr rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir0 γB'))) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (iExactEq Hmeta; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        · iunfold bootBackendNewM
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok
          iunfold bootLeft
          iframe HwbL HoAB
    · icases Hr with ⟨%hlt, -, HRk, -, %is, %b2, %γB2, %Hbe', Hst, #Hregd, Hown, Hrt, HrN, #HhkN, HpathN, HR',
        #HbfN, Hren⟩
      subst Hbe'
      obtain rfl := hIrN (by exact hlt)
      let γA2 := γA.withPh (futPhys πN γB2)
      ihave #HinvA2 : inv applyN (consInv (GF := GF) γA2 TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) γA2 TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      ihave #HmSA2 := bootstrapBackend.metaSnap.rows hMS cl γA2 Lk $$ HinvA2
      -- the load's supply at the snapshot's index: its pair (`HRSp`) and the boot index, minted before the
      -- boot ends
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok γA2 from rfl]
      imod boot_mint (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi2⟩
      imod boot_end (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok with #HbtEnd2
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ihave #HprN := HRSp $$ %hlt'
      ihave #Hsup2 : iprop(⌜(if beE then ms.1 else W64 0) = γA2.m0.1 ∨ (if beE then ms.1 else W64 0) = W64 0⌝ ∗
          ciLoadSup (GF := GF) cl γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩) $$ []
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · ipureintro; simp
          iunfold ciLoadSup
          icases HprN with (%h | #h)
          · ileft; ipureintro
            show (stLoaded γA2 ⟨W64 0, ms.1, W64 0, false⟩ = ⟨W64 0, ms.1, W64 0, false⟩)
            simp [stLoaded]; exact h
          · iright; imodintro; iframe h; iexact Hbi2
        · simp only [↓reduceIte]
          isplitr
          · ipureintro; left; rfl
          iapply ciLoadSup_of_loaded
          simp [stLoaded, γA2, πN]
      ihave Hst : applyThread (GF := GF) γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩ $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      -- the snapshot's backend: the constructor's post and its payment rights
      iunfold recSnapNewM at HrN
      icases HrN with ⟨HrN, #HbmN⟩
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnB2, #HnSC2, ⟨Ho2, Hwb2a⟩, HnV2, HnH2, HnRB2, HnRd2, HnDl2, HnFk2, HnSr2, HnTok2⟩
      icases toks_take γB2.wb backend.wbInit (N + 7) (by omega) $$ Hwb2a with ⟨Hwb2a, HwbL2⟩
      icases toks_take γB2.wb _ 1 (by omega) $$ Hwb2a with ⟨-, Hwb1N⟩
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨HnRd2, HrdM⟩
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdM HoM]
      · iunfold metaSlot; iframe HrdM HoM
      wp_if_destruct
      · (try wp_auto)
        -- the post, at `γA2`, the snapshot's backend
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hDs hlt, rfl⟩
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        isplitr
        · ipureintro
          exact ⟨hlt, rfl, rfl⟩
        iexists is
        ihave HpathN := openOutM_congr rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx2)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πN γB))
            (metaTMR cl (futPhys πN γB) γB (bootP (storage.openLimit cfg)) (IrN γB)))
          (γ' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gx2 (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P (IrN γB'))) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; first | exact hk | simp
            iexact Hls
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewM
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2
          iunfold bootLeft
          iframe HwbL2 HoAB
      · -- `beExist`
        -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
        wp_apply (hSize γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2) $$ [$Hbpkg $HnB2] as %s1 -
        wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2) $$ [$Hbpkg $HnB2] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
        -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
        ihave Hst : applyThread (GF := GF) (γA2) ⟨ms.1, γA2.m0.1, W64 0, false⟩ $$ [Hst]
        · try simp only [↓reduceIte]
          iexact Hst
        ihave #HmV := bootMetaAt_gate (γA2) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨ms.1, γA2.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp [γA2, πN] | simp [γA2, πN, futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvA2 []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iunfold bootMetaAt at HbmN
          icases HbmN with ⟨-, #HbmN⟩
          iexact HbmN
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA2.m0)
            iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread γA2 ⟨ms.1, γA2.m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          -- the error: logged, returned, the deferred `be.Close()`
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot2
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
          · iframe Hos2 HoM
          ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
          · iframe Hoh2 Hop2 Hos2
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg)) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2
          wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2))) b2 iprop(True) iprop(True) (bmJ σ.base.index' Ds is).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnB2 HnSC2 Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        -- the post, at `γA2`, the snapshot's backend
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hDs hlt, rfl⟩
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        isplitr
        · ipureintro
          exact ⟨hlt, rfl, rfl⟩
        iexists is
        ihave HpathN := openOutM_congr rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx2)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πN γB))
            (metaTMR cl (futPhys πN γB) γB (bootP (storage.openLimit cfg)) (IrN γB)))
          (γ' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gx2 (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P (IrN γB'))) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; exact hk
            iexact Hls
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewM
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnB2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2
          iunfold bootLeft
          iframe HwbL2 HoAB
  · -- (S6) the files torn: the snapshot at a pair `p` above the files' base index (`nt` false: a backend file)
    icases Hto with ⟨%Herr, Hft, %p, %hpb, Hsn, Hr⟩
    obtain ⟨Herr, hntF⟩ := Herr
    subst Herr
    have hbeT := hbeT hntF
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ |
      ⟨%hlt, %π1, %D1, %W1, %γd1, %R1, %K1, %hπ1, -, -, -, %is, %b2, %γB2, %Hbe', Hst, -, Hown, Hrt, HrN, -, -, -, -, -⟩)
    · -- the skip: the opened backend kept
      subst Hbe'
      icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, HslN, -, -⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · exfalso; simp at hbeT
      -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
      wp_apply (hSize γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s1 -
      wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
      -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
      ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
      · iexact Hst
      ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
      · iunfold bootMetaAt
        isplitr
        · ipureintro; rfl
        iexact Hmeta
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
          iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
      · iapply pureMeta_viewOpen
      iunfold metaSlot at Hslot
      icases Hslot with ⟨HrdV, HoV⟩
      (try wp_auto)
      cases ev with
      | ok ei =>
        -- the error: logged, returned, the deferred `be.Close()`
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoV]
        · iframe Hos HoV
        ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg)) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b
        wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB))) b iprop(True) iprop(True) md0.tagOf) $$ [Hop1] as %ec2 -
        · iframe HnB HnSC Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro
        intro h; cases h
      | nil =>
      (try wp_auto)
      iapply HΦ
      iright; iright
      iframe Harea Hft
      isplitr
      · ipureintro; exact ⟨rfl, hntF⟩
      iexists _, p
      iframe «$r0»
      isplitr
      · ipureintro; exact hpb
      iexact Hsn
    · -- the recovery at `p`: the revival's backend
      subst Hbe'
      iunfold recSnapNewM at HrN
      icases HrN with ⟨HrN, #HbmN⟩
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnB2, #HnSC2, ⟨Ho2, -⟩, -, -, -, HnRd2, -, -, -, -⟩
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨-, HrdV⟩
      wp_if_destruct
      · exfalso; simp at hbeT
      -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
      wp_apply (hSize γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2) $$ [$Hbpkg $HnB2] as %s1 -
      wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2) $$ [$Hbpkg $HnB2] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
      -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
      ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ $$ [Hst]
      · try simp only [↓reduceIte]
        iexact Hst
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdV HoM]
      · iunfold metaSlot; iframe HrdV HoM
      ihave #HinvB2 : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]
        iexact Hinv
      ihave #HmV := bootMetaAt_gate (γA.withPh (futPhys π1 γB2)) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp | simp [futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvB2 []
      · iunfold bootMetaAt
        isplitr
        · ipureintro; rfl
        iunfold bootMetaAt at HbmN
        icases HbmN with ⟨-, #HbmN⟩
        iexact HbmN
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γA.withPh (futPhys π1 γB2)).m0)
          iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
      · iapply pureMeta_viewOpen
      iunfold metaSlot at Hslot2
      icases Hslot2 with ⟨HrdV, HoM⟩
      (try wp_auto)
      cases ev with
      | ok ei =>
        -- the error: logged, returned, the deferred `be.Close()`
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg)) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2
        wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2 iprop(True) iprop(True) (bmJ p.1 D1 is).tagOf) $$ [Hop1] as %ec2 -
        · iframe HnB2 HnSC2 Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro
        intro h; cases h
      | nil =>
      (try wp_auto)
      iapply HΦ
      iright; iright
      iframe Harea Hft
      isplitr
      · ipureintro; exact ⟨rfl, hntF⟩
      iexists _, p
      iframe «$r0»
      isplitr
      · ipureintro; exact hpb
      iexact Hsn

set_option maxRecDepth 100000 in
theorem bootstrapBackend.wp_proof
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.law (GF := GF))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hRS : recoverSnapshot.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg haveWAL rp N cl Lk Ir hdd hcfg hN hdbo
  rcases haveWAL with _ | _ <;> rcases rp with _ | ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩
  · -- the first start (`haveWAL = false`)
    dsimp only
    wp_start as ⟨#Hzlg, Hfg, #Hvoff, #Htp, Hfree, HLB, HIr⟩
    wp_auto
    wp_apply wp_with_defer as %defer defer
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamedSuffix Hcf "F"
    ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
    -- `fileutil.Exist(cfg.BackendPath())`: `false`, the name free
    ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
    · iPkgInit
    wp_apply (hExF (config.backendPathOf cfg.DataDir')) $$ [$Hfupkg $Hfree] as Hfree
    (try wp_auto)
    -- `cindex.NewConsistentIndex(nil)`
    ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
    · iPkgInit
    -- (bootstrap restart S4-A) the apply protocol's registry and dead count, named by the pair predicate
    imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
    imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
    wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
    -- `storage.NewBackendHooks(cfg.Logger, ci)`
    ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
    · iPkgInit
    wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
      as %bh #Hbh
    (try wp_auto)
    -- the apply protocol's names: a placeholder current backend (never opened), and the boot
    -- backend's physical names `π0`, announced at the open (`snap_create`), made current by
    -- `ci.SetBackend` (`wp_ci_swap`)
    imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
    icases ghostVar_halves γmt0 _ $$ Hmt0 with ⟨Hmt0a, Hmt0b⟩
    imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
    imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
    imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) $$ Hidx Hreg0 Hdn0 HLB
      with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
    obtain ⟨hγci, hγm0, -, hγreg, hγdn⟩ := Hγ0
    -- (keepfix (c)) a fresh backend: no raft-term key (`consInv_alloc`'s default `rk0 := none`)
    let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (W64 0, W64 0), γmt0, γmt0, γmt0, none⟩
    imod hWA with ⟨%gx, HwReg, HlateW⟩
    have hlim0 := hcfg.2.1
    have hlim1 := hcfg.2.2.1
    obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
      bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
    ihave #HmS := bootstrapBackend.metaSnap.rows hMS cl γ0 Lk $$ Hinv
    have hm0 : metaIs (∅ : backend.Data) π0.m0 := ⟨rfl, rfl⟩
    have hr0 : metaRaftTermOf (∅ : backend.Data) = π0.rk0 := rfl
    ihave #Hpr0 : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair (GF := GF) cl π0.m0.1 π0.m0.2) $$ []
    · ileft; ipureintro; rfl
    ihave Hcreate := snap_create (Rw := TRow.triv) cl γ0 π0 (bootP (storage.openLimit cfg)) ∅
      (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir) $$ HmS Hpr0 Hinv Hpd0 Hmt0a HlateW HIr
    ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
    · rw [hγci, hγreg, hγdn]; iexact HisCI
    ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
    · rw [hγci]; iexact Hrt
    ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
    · iPkgInit
    ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
    · iPkgInit
    ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
      (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir)
      $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
    -- `storage.OpenBackend(cfg, beHooks)`: the fresh file
    ihave Hfile := fileHolds_of_fileFree _ $$ Hfree
    wp_apply (storage.OpenBackend.spec_plain hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) ∅
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB)))
        (snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) Ir)) $$ [Hfile Hcreate Hfg]
      as %b %γB ⟨Hnew, #HhkAt, #Hbfile, Hpath, -⟩
    · iframe Hfile
      iunfold storage.openPre
      iframe Hfg Hhooks Hvoff Hzlg
      isplitr
      · ipureintro; exact ⟨hdbo, hcfg.1, hWf, rfl, hdd⟩
      iapply storage.freshK_plain $$ Hcreate
    (try wp_auto)
    iunfold backend.newPostK at Hnew
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HnB, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok⟩
    iunfold snapOpenK at HnK
    icases HnK with ⟨HnCls, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
    -- `ci.SetBackend(be)`: the protocol moves to the boot backend's names
    let π' := futPhys π0 γB
    -- (bootstrap restart S4-A) a boot swap: the placeholder's batch-lock mirror half (it never had a lock)
    -- makes it dead
    wp_apply (wp_ci_swapBoot hSB γ0 cil ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, W64 0, W64 0, false⟩ π' jf γcf
        GoInterface.nil (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl
        ⟨by simp [ciEff, π', π0], by simp [ciEff, π', π0]⟩ (by simp [ciEff, hγm0, π', π0]) (Lk := Lk))
      $$ [Hst Hown Hrt0 Hmt0b Hwr0 Htcf Hbtok HmtP] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0⟩
    · iframe HisCI0 Hinv Hst Hown Hrt0 Hwr0 Htcf Hidxf Hbtok HmtP
      iexact Hmt0b
    (try wp_auto)
    -- the boot backend's payment rights, back from the futures: `bootLeft N`, the session's
    -- write-back, `Finalize`'s, the open token
    iunfold futStash at Hfs
    icases Hfs with ⟨Hnwb, Hnop⟩
    ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
    · iunfold backend.bOpen; iframe Hnop HnCls
    icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
    have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
    icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
    icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
    icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
    -- `schema.CreateMetaBucket(be.BatchTx())`
    wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
    wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
      $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
    · iunfold backend.wbTok; iexact Hwb1
    (try wp_auto)
    -- `if cfg.BootstrapDefragThresholdMegabytes != 0`: not taken (`bootCfgOk`)
    have hdf := hcfg.2.2.2.1
    wp_if_destruct
    rotate_left
    · exact absurd hdf Hif
    -- `cfg.Logger.Info("restore consistentIndex", zap.Uint64("index", ci.ConsistentIndex()))`: the
    -- index loaded from the fresh backend's meta reads, `0`
    -- (2026-11-29, the meta-read fix) the load's reader slot, borrowed for the call and given back: a
    -- slot of the constructor's and a share of the stock's (the open token whole, then split)
    ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
    · iframe HoA HoB
    rw [Qp.half_add_half]
    icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
    have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
    icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
    icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
    ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
    · iunfold metaSlot; iframe HrdM HoM
    ihave HmB := HmetaN $$ HnB Hsl
    wp_apply (wp_ci_getAt (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) (γ0.withPh π') cil γB
        (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, W64 0, W64 0, false⟩ rfl (Lk := Lk)
        (M := bootTok γ0) (hM := lkMoveK_boot (γ0.withPh π') Lk))
      $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
    · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
      isplitr
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      -- (keepfix-d) the fresh backend's index is 0
      ileft; ipureintro; intro _; simp [π', π0]
    -- (bootstrap restart S4-A) the boot ends
    imod boot_end (Rw := TRow.triv) γ0 (Lk := Lk) $$ Hinv Hbtok with #HbtEnd
    ihave #HbtEnd : bootEnded (GF := GF) (γ0.withPh π') $$ []
    · rw [show bootEnded (GF := GF) (γ0.withPh π') = bootEnded γ0 from rfl]; iexact HbtEnd
    ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    wp_apply hU64 as %f0 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    -- the post, at the names `γA := γ0.withPh π'`, the instance `bootKB γB b gx`, the data `∅`
    have hsl : stLoaded (γ0.withPh π') ⟨W64 0, W64 0, W64 0, false⟩ =
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ := by
      simp [stLoaded, π', π0]
    rw [hsl]
    -- the borrowed slot back, the meta reads kept (persistent)
    iunfold applyMetaAt at HmB
    icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
    iunfold metaSlot at Hsl
    icases Hsl with ⟨HrdM, HoM⟩
    ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
    · iframe HnRd HrdM
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
      bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists _, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), (∅ : backend.Data)
    iframe «$r0»
    isplitr
    · ipureintro
      refine ⟨rfl, ⟨rfl, rfl⟩, rfl, mvcc.keyView_of_dget hbr' (fun _ => rfl), fun _ _ => rfl, rfl⟩
    isplitl [Hst Happ Hown Hrt HwReg Hpath]
    · iunfold bootBackendRows
      iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
      isplitr
      · ipureintro; rfl
      isplitr
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      isplitr
      · iexists cfg.Logger'; iexact Hbh
      -- (2026-11-29, the meta-read fix) the meta reads at a slot the caller pays, from the open's
      -- `isMetaBackend` (persistent) at the boot backend's names, which the protocol's carry
      isplitr
      · iintro Hsl
        iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl)
        iunfold applyMetaAt
        isplitr
        · ipureintro; exact Hbq
        isplitl [Hsl]
        · iExactEq Hsl; rfl
        iexact Hmeta
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · iexact HmS
      ipureintro
      exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
        hclP'⟩
    isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HwbL HoAB]
    · iunfold bootBackendNew
      iunfold backend.newPostK
      iunfold backend.newPostKM
      -- `rw`, not `simp only`: `bootKB_P_eq` is `rfl`, so `simp` would rewrite without a proof and
      -- leave the kernel a definitional check under `[∗list] _ ∈ List.replicate rdSlotsN ()`, which it
      -- did by unfolding the `2 ^ 30`-element list (2026-11-24: a timeout, then 175 GB at no bound)
      rw [bootKB_P_eq]
      iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok
      iunfold bootLeft
      iframe HwbL HoAB
    iunfold backend.wbTok
    iexact Hwb2

  · dsimp only
    wp_start as ⟨-, -, -, -, Hf, -, -⟩
    iexfalso; iexact Hf
  · dsimp only
    wp_start as ⟨-, -, -, -, Hf, -, -⟩
    iexfalso; iexact Hf
  · -- the restart (`haveWAL = true`): `bootstrapBackend.wp_proofRestartAt`'s instance at the files not torn (S6)
    dsimp only
    iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, ⟨%hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp⟩, HLB, HIr⟩ HΦ
    wp_apply (bootstrapBackend.wp_proofRestartAt true walFilesR (fun _ => iprop(True)) (fun _ => iprop(False))
        hBP hExF hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut hUR hID hName hSafe hWA hMS hExH hRS
        hSize hSIU hHB hI64 hStr hVal hErr hZE hClose
        cfg N cl a id cid σ Hs qp D m0 Ds ms R' iprop(True) Lk Ir hdd hcfg hN hdbo (fun h => nomatch h))
      $$ [Hfg Hfile Hfiles Harea HRS HLB HIr] as %bkl %err Hr
    · iframe Hfg Hfile Hfiles Harea HRS HLB HIr; try iframe #
      isplitr
      · ipureintro; exact hprem
      isplitr
      · iintro !>; itrivial
      iintro %j %hj Hf; iexfalso; iexact Hf
    iapply HΦ
    icases Hr with (Hr | ⟨%Herr, Harea, Hfiles, -, Hr⟩ | ⟨%hto, -⟩)
    · ileft; iexact Hr
    · iright; iframe Harea Hfiles Hr; ipureintro; exact Herr
    all_goals first | exact hto.elim | exact absurd hto.2 (by decide) | simp at hto


/-- (bootstrap restart S6, 2026-12-03, P1) **`bootstrapBackend`'s restart arm on the crash contract's files, maybe torn**
(`bootstrapBackend.specRestartT`): `wp_proofRestartAt`'s instance over `recoverSnapshot.specT`. -/
theorem bootstrapBackend.wp_proofRestartT
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.law (GF := GF))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hRS : recoverSnapshot.specT (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartT (GF := GF) (hG := hG) := by
  intro γd img Rm
  exact bootstrapBackend.wp_proofRestartAt false walFilesRT
    (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd)
    hBP hExF hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut hUR hID hName hSafe hWA hMS hExH
    (hRS γd img Rm) hSize hSIU hHB hI64 hStr hVal hErr hZE hClose

end proof

end EtcdGrove
end Perennial

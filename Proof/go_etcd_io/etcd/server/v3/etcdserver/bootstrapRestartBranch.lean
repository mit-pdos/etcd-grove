/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRestartBranch.lean`: `bootstrap(cfg)` at a crash restart
whose backend is at or above the WAL's base (`bootstrap.go:53-160` at the etcd pin, the `haveWAL` branch), for a form
`Fw` of the files (`bootstrap.wp_proofRestartBranchAt`), straight-line over its callees' specs, the restart's leaf
lemmas (`BootRestartFs`, `RestartWalProbe`, `BootRestartWal`, `BootRestartConf`, `BootRestartSnap`, `BootRestartImg`,
`BootRestartCore`) and the decided `?` laws; and its instance at `walFilesR` from `bootstrapBackend.spec`
(`bootstrap.wp_proofRestartBranch`). (Eleventh session) The second case, the backend behind the WAL's base
(`bootstrap.wp_proofRestartRecoverAt`), the same way over `bootstrapBackend`'s recovery arm, and the instances of both
cases at `walFilesRT` (`…BranchT`, `…RecoverT`; S6, 2026-12-03: over `bootstrapBackend.specRestartT`, the torn outcome to the end by `bootRestart_torn_tail`). Lean-first; bootstrap restart S5 (2026-12-03, tenth session),
`notes/bootstrap-restart-s5.md`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRestartBranch
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRaft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWalDirWriteable
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootClusterImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeers
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__MemberDir
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__PeerDialTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NewRoundTripper
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Uint
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Error
public import Spec.fmt.ErrorfWrap
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTermCC
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartFs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartWal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartConf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartSnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartImg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartCore
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWALFromSnapshotTorn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootGracefulCore

@[expose] public section

-- Build speed: the unused-variables linter cost 3.0s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section gaps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A network for `bootstrapCluster`'s round tripper (as the first start's `bootRestart.anyNet`: any does, and
`bootstrap` sends nothing). -/
def bootRestart.anyNet : http.HttpNet GF where
  proto _ :=
    { req := (fun _ _ => (iprop(True) : IProp GF))
      req_pers := (fun _ _ => inferInstance)
      resp := (fun _ _ _ _ => (iprop(True) : IProp GF))
      resp_pers := (fun _ _ _ _ => inferInstance)
      rhdr := (fun _ _ => True)
      streamed := (fun _ => False)
      sreq := (fun _ _ _ _ => (iprop(True) : IProp GF))
      sreq_pers := (fun _ _ _ _ => inferInstance) }

end gaps

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

universe u

/-- (S6, 2026-12-03) **The torn files at any pair**: torn, so at `s` or torn (`walFilesSnapT`'s right disjunct). -/
theorem walFilesTorn_walFilesSnapT (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) :
    walFilesTorn (GF := GF) a id cid σ Hs ⊢ walFilesSnapT a id cid σ Hs s := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesTorn walFilesSnapT
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, #Ht⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  isplitr
  · ipureintro; exact hf
  iright; iexact Ht

set_option hygiene false in
/-- (S6, 2026-12-03) **The torn outcome of `bootstrapBackend`, to the end** (both cases of the core): the files
torn, `IsDirWriteable` keeps them (G9b, `specAt_Torn`), and `bootstrapWALFromSnapshot` does not return on them
(`specTorn`: `openWALFromSnapshot` `Fatal`s on the torn incarnation). Unhygienic: it names the core's hypotheses
(`Hto`, `hWD`, `hWALDir`, `hInfo`, `hWrap`, `hBWT`, `HΦ`, `Htok`, ...), the same in both proofs. -/
macro "bootRestart_torn_tail" : tactic => `(tactic| (
  icases Hto with ⟨%Hto, Harea, Htorn, %bk, %s, Hbk, %Hs1, %co, Hsnap⟩
  obtain ⟨Heq, Hnt⟩ := Hto
  subst Heq
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())`
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  have hWDT := bootstrapWalDirWriteable.specAt_Torn hWD a id cid σ Hs qp
  rw [Hadir'] at hWDT
  wp_apply hWDT $$ [Htorn Harea] as %werr ⟨#Hwe, Htorn, Harea⟩
  · iframe Htorn Harea; try iframe #
  cases werr with
  | ok wi =>
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
    rw [show (go!"cannot write to WAL directory: %w" : GoString) =
      go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
    wp_apply (hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
      $$ [Hasl] as %e0 -
    · iframe Hasl Hwe'
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  | nil =>
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)`: no return on the torn files
  wp_apply hInfo
  · iexact Hzlg
  ihave Hfs := walFilesTorn_walFilesSnapT a id cid σ Hs (snapPairOf (Option.map SnapC.model
      (some (⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩ : SnapC)))) $$ Htorn
  have hne : snapPairOf (Option.map SnapC.model
      (some (⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩ : SnapC))) ≠ basePair σ := by
    intro h
    have h1 : s.1 = σ.base.index' := congrArg Prod.fst h
    rw [h1] at Hs1
    simp at Hs1
  wp_apply (hBWT Hnt cfg bkl (DFrac.own 1) bk (DFrac.own 1)
      (some ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) a id cid σ Hs qp Hcok.2.2.2.2.2.2.1 Hadir' Hdne Hia Hca
      Hpf hne) $$ [Hbk Hsnap Hfs Harea] as %bw %e Hf
  · simp only [snapOptCC]
    iframe Hbk Hsnap Hfs Harea; try iframe #
  iexfalso; iexact Hf))

theorem bootstrap.wp_proofRestartBranchAt (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (nt : Bool) {X : Type u} (Ph : X → GoString → IProp GF) (Tk : X → w64 → IProp GF)
    (rdOk : Bool → Prop)
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hBack : ∀ x (rd : Bool), rdOk rd → bootstrapBackend.specRestartAt (GF := GF) (hG := hG) nt Fw (Ph x) (Tk x) rd)
    (hWD : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hBW : bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG))
    (hBWT : nt = false → bootstrapWALFromSnapshot.specTorn (GF := GF) (hG := hG))
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG))
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG))
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hReo : wal.Reopen.specSrv.law (GF := GF) (hG := hG))
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hUint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)) :
    bootstrap.specRestartBranchAt (GF := GF) (hG := hG) nt Fw Ph Tk rdOk := by
  intro _ cfg U γ id N dir ps σ Hs i L D M a Rk γd img Rm Lk Ir rd C hFw hrd Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hbl Hbeq Hid HidOk Hdir Hpure Hsot
  obtain ⟨Hbi, Hic, Hrf, Hbc, Hb0, Hcok, Hfnc, Hwd, Hdb, Hwb, Hst, Hvot, Hcv, Hit, Hbnd⟩ := Hpure
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by have := Hbnd; unfold backend.rdPoolN at this; omega⟩
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro #Hpkg Himg #Hpair
  icases Himg with ⟨%γk, %A, %u, ⟨%Hk0, %HI, -, %HsvI⟩, -⟩
  wp_start as ⟨#Hzlg, Hfg, Hvoff, #Hro, Hrauth, HMc, ⟨⟨%cid, %Hadir, Hfw⟩, Hbf⟩, ⟨%qp, Harea⟩, #Htp, Hdirs, Hsd,
    ⟨%x, #Hph, Htake⟩, HRk, Htok, HLB, HIr⟩
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %Hfacts⟩
  obtain ⟨Hia, Hca, Hpf⟩ := Hfacts
  have Hadir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := dataDir_len_of_walDir Hadir a.fits
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  have Hdne : a.dir ≠ [] := by rw [Hadir']; exact Hwne
  have Hcpos : 0 < σ.commit := by omega
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hUint as %f0 -
    wp_apply hBytes as %hs -
    wp_apply hStr as %f1 -
    wp_apply hInt as %f2 -
    wp_apply hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  iunfold srvRestartDirs at Hdirs
  icases Hdirs with ⟨Hdd, Hmd⟩
  -- (2) `TouchDirAll(cfg.DataDir)`
  wp_apply (bootFs.restartDir_touch hTouch cfg.DataDir' cfg.Logger') $$ [Hdd] as %terr Ht
  · iframe Hdd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hdprobe, Hab1⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  -- (AR-10 graceful rows, 2026-12-03) the data directory back as a restart's `TouchDirAll` takes it, for `bootOkR`
  icases bootFs.restartDir_of_probe _ $$ [Hdprobe Hab1] with ⟨HrDd, Hab1⟩
  · iframe Hdprobe Hab1
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (bootFs.restartDir_touch hTouch (path.joinModel [cfg.DataDir', go!"member"]) cfg.Logger') $$ [Hmd]
    as %terr Ht
  · iframe Hmd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hmprobe, Hab2⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`, its restart arm
  have hSnapT := hSnap cfg (.restart γd img Rm C) Hlen trivial
  try simp only at hSnapT
  wp_apply hSnapT $$ [Hsd Hab1] as %ss ⟨#Hss, #Hsdo, HC⟩
  · iframe Hsd Hab1; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())`: `true`
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  have hExT := wal.Exist.wp_filesFw hEx Fw hFw a id cid σ Hs qp Hia Hcpos
  rw [Hadir'] at hExT
  wp_apply hExT $$ [Hfw Harea] as %hb ⟨%Hhb, Hfw, Harea⟩
  · iframe Hfw Harea
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())`: not `true`
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  have hUnT := wal.Unsaved.wp_filesFw hUn Fw hFw cfg.Logger' a id cid σ Hs qp Hia Hca Hcpos
  rw [Hadir'] at hUnT
  wp_apply hUnT $$ [Hfw Harea] as %ub %uerr ⟨%Hub, Hfw, Harea⟩
  · iframe Hfw Harea; try iframe #
  subst Hub
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hStr as %f1 -
      wp_apply hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hWarn
      · iexact Hzlg
      wp_join_done
  -- (12) `bootstrapBackend(cfg, true)`: the skip arm (the backend at or above the WAL's base)
  have Hm0 : metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D := ⟨imageRestAt_metaIs HI, HsvI⟩
  have Hbase : uint.Z σ.base.index' ≤ uint.Z i := by
    have : σ.b = uint.nat σ.base.index' := rfl
    simp only [uint.nat] at this Hbi
    word
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  wp_apply (hBack x rd hrd cfg N γ.cl a id cid σ Hs qp D (i, metaTermOf D) D (σ.base.index', W64 0) iprop(True) Rk Lk Ir
      (fun _ _ => iprop(True)) Hlen Hcok Hwb Hdb (fun h => ⟨imageRestAt_ne_empty HI, Hwd, Hsot h⟩) bootQMono_true)
      $$ [Hfg Hvoff Hbf Hfw Harea HRk Htake HLB HIr HQt] as %bkl %berr Hb
  · iframe Hfg Hvoff Hbf Hfw Harea HLB HIr HQt; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hadir', Hdne, Hia, Hca, Hpf, fun h => absurd h (by simp only; word), Hm0, rfl,
        fun h => absurd h (by simp only; word)⟩
    isplitr
    · icases Hpair with (%H0 | #Hp)
      · ileft; ipureintro; exact H0
      · iright; iexact Hp
    isplitr
    · iintro %h; iexfalso; ipureintro; simp only at h; word
    isplitr
    · imodintro; iintro %h; iexfalso; ipureintro; simp only at h; word
    -- (S6) the torn input and the revival's take
    first
      | (isplitr; (· iintro !>; iexact Hph); isplitl [HRk]; (· iexact HRk); iexact Htake)
      | (isplitl [HRk]; (· iexact HRk); iexact Htake)
  icases Hb with (%Hne | Hb | Hto)
  rotate_right
  · -- (S6) the files torn: `IsDirWriteable` keeps them (G9b), and `bootstrapWALFromSnapshot` does not return
    -- on them (`specTorn`: `openWALFromSnapshot` `Fatal`s on the torn incarnation)
    bootRestart_torn_tail
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  icases Hb with ⟨%Heq, Harea, Hfw, HRk, %bk, %γA, %cil, %d, %Dn, Hbk, %Hbk0, ⟨%co, Hsnap⟩, Hrows, Hnew, Hwbt, Hbr⟩
  subst Heq
  icases Hbr with (⟨%Hskip, -⟩ | ⟨%Hrec, -, -⟩)
  rotate_left
  · exfalso; (try simp only at Hrec); word
  obtain ⟨-, hDn, Hm0eq⟩ := Hskip
  subst Dn
  obtain ⟨HbeEx, HbD⟩ := Hbk0
  have HbeT : bk.beExist' = true := by
    cases h : bk.beExist'
    · exact absurd (HbeEx h) (imageRestAt_ne_empty HI)
    · rfl
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())`
  ihave Hfw := walFilesOpens_RT hFw a id cid σ Hs $$ Hfw
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  have hWDT := bootstrapWalDirWriteable.specAt_RT hWD a id cid σ Hs qp
  rw [Hadir'] at hWDT
  wp_apply hWDT $$ [Hfw Harea] as %werr ⟨#Hwe, Hfw, Harea⟩
  · iframe Hfw Harea; try iframe #
  cases werr with
  | ok wi =>
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
    rw [show (go!"cannot write to WAL directory: %w" : GoString) =
      go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
    wp_apply (hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
      $$ [$Hasl $Hwe'] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  | nil =>
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)`
  wp_apply hInfo
  · iexact Hzlg
  have Hle : uint.nat γA.m0.1 ≤ uint.nat σ.hs.Commit' := by
    rw [Hm0eq]; exact Hic
  wp_apply (bootRestart.walFromSnap_wp hBW cfg bkl bk co a id cid σ Hs qp γA cil d γ.cl N D Hfnc
      Hcok.2.2.2.2.2.2.1 Hadir' Hdne Hle Lk Ir rd) $$ [Hbk Hsnap Hfw Harea Hrows Hnew]
    as %bwl %w %hp %esl %mp ⟨Hbw, Hbk, Hsnap, Hrows, Hnew, Harea, Hmp, Hhs, %σr, %esL, -, #Hesl, Hents, Hreo,
      %Hσr⟩
  · iframe Hbk Hsnap Hfw Harea Hrows Hnew; try iframe #
  icases bootBackendRowsRAt_pure cfg bk γA cil d γ.cl σ.hs.Term' Lk rd $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hInfo
  · iexact Hzlg
  have hClusT := hClus cfg bwl U bootRestart.anyNet prt (DFrac.own 1)
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) (DFrac.own 1) (snapshotMetadata.mk id cid)
    (fun h => absurd h Hbwnn) (fun _ => rfl)
  simp only [Hbwnn, ↓reduceIte] at hClusT
  wp_apply hClusT $$ [Hmprobe Hbw Hmp] as %c %cerr ⟨Hbw, Hmp, Hc⟩
  · iframe Hmprobe Hbw Hmp; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (%Hne | ⟨%Heq, Hmprobe, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNew at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostK at Hnew
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be none) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hInfo
  · iexact Hzlg
  have hStorT := bootstrapStorage.spec_restart hStor a cfg bkl bwl c bc (DFrac.own 1) (DFrac.own 1) cid Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)`, its restart arm
  -- (G12b) the bootstrap log applied: AR-11's `bootLen ≤ i`, through G12c's equation
  -- (F12, 2026-12-10, #84 7579604207) the image's tracked membership buckets are the rest model's, which are an image
  -- of its members (the contract's premise, beside the cluster version's)
  -- (F12 (A1), 2026-12-10) at the applied boot prefix's members (`restModelAt`, `k = min i bootLen`)
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P D))
      (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem := by
    have h := image_clusterImageOk_mem d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (ms := (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem)
      (by rw [Hk0]; exact Hcv.2)
    exact h
  -- (F12 (A7), 2026-12-10) `Finalize`'s B9 (F-1's E1′ form) at the boot members' URL map: the local member is a
  -- boot member whether or not among the applied prefix's (`restMemAt_finalizeOk`)
  have Hfo := restMemAt_finalizeOk ps γ.boot L id (min (uint.nat i) γ.boot.length) Hst Hlog Hpsnd Hidps
  iunfold bootBackendNew at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hFinT := hFin cfg U c sl bc (bootstrappedStorage.mk bkl bwl) bk
      (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem (membership.memUrls (memBoot γ.boot)) none
      (fun h => nomatch h) (fun _ => ⟨HbeT, Himgok, Hfo.1, Hfo.2.1, Hfo.2.2, Hvot⟩)
      Hbe1 HbeM HbeR HbeC
  simp only [↓reduceIte, ← backend.newPostK_eq] at hFinT
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
  rw [imageRestAt_withMemBkts HI] at *
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootNewPostIn at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be none) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk) (fun hv => by
    have h := image_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat i) γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) the snapshot's conf state from the backend's members
  icases snapCC_meta_open bk.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (bk.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (bootRestart.confState_wp hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (membersDecode_rbData_of_image d HI) HbeM HbeR)
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  -- the new conf state into the snapshot's metadata
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  -- the log line
  wp_apply (hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hUint64 as %f0 -
  wp_apply (hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc bk.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp : IProp GF)
    $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hInfo
  · iexact Hzlg
  icases walReopened_ents a inj id cid w σ Hs (basePair σ) σr $$ Hreo with ⟨Hreo, %Hwe⟩
  obtain ⟨Hw, cut, hW, hrd⟩ := Hwe
  ihave Hez := entsPtsZ_of_walEntsIn esl esL Hw cut (basePair σ) σr σ hW hrd Hσr.2 $$ [Hesl Hents]
  · iframe Hents; iexact Hesl
  have hRaftT := hRaft cfg U c bwl bc (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp)
    (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (snapshotMetadata.mk id cid) σ cc.model (DFrac.own 1)
    DFrac.discard (by intro h; cases h)
  simp only [↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hmp Hsa Hhs Hez] as %rl ⟨Hbw, %bv, Hr, Hraft, Hmp, -, -⟩
  · iframe Hbw Hmp Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · rw [Hid]; exact HidOk.1
      · rw [Hid]; exact HidOk.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  -- the record, and `bootOkR` from its parts
  have hpe : ps = bootGo.ps U cfg.InitialClusterToken' := Hvs.symm.trans Hvsb
  have hsort := restMemAt_idsSorted γ.boot L ps (min (uint.nat i) γ.boot.length) Hst Hlog Hpsnd (by
      rw [hpe]; exact bootGo.ps_lt U _ (by rw [← hpe]; exact Hpsnd))
  have hcs : v3ConfStateIs D cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys D (backend.rbData d.P D) (membersDecode_rbData_of_image d HI)
      (rbData_members d D) keys Hkeys Hknd
  -- (AR-10 graceful, 2026-12-03; until then from the premise `M = ∅`) the rebuilt storage's own cell is none of
  -- the registered storages' (`bootRaftBuiltR_fresh`)
  icases bootRaftBuiltR_fresh M _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  -- (AR-10 graceful rows, 2026-12-03) the member directory back too: `bootOkR`'s `srvRestartDirs`
  icases bootFs.restartDir_of_probe _ $$ [Hmprobe Hab2] with ⟨HrDm, -⟩
  · iframe Hmprobe Hab2
  ihave HrDirs : srvRestartDirs (GF := GF) cfg.DataDir' $$ [HrDd HrDm]
  · iunfold srvRestartDirs; iframe HrDd HrDm
  ihave Hok := bootRestart.okR hReo hRows cfg γ id N dir σ Hs i L D M _ _ (bootstrappedStorage.mk bkl bwl) bk
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) bc bv γA cil d cid cc.model ps a (basePair σ) σr
    qp Hadir' Hrf Hia Hca hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort
    (restMemAt_dir γ.boot L ps _ dir Hst Hlog Hpsnd Hdir)
    (memBootUrls_dir ps γ.boot dir Hlog Hdir) rfl Hbcid Hbcrm
    hcs HbD (by rw [Hm0eq]) Lk Ir rd $$ [«$r0» Hs Hbk Hbw Hc Hr Hreo Harea Hraft Hrauth Hdone Hrows Hnew Hck HrDirs]
  · iframe «$r0» Hs Hbk Hbw Hc Hr Hreo Harea Hraft Hrauth Hdone Hrows Hnew Hck HrDirs; iframe Hss
    iexact HprtOk
  imod Hok
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  iframe Hok HMc HRk Hsdo HC

/-- **The core's second case** (the `.snap.db` recovery; `Spec/.../bootstrapRestartBranch.lean`,
`bootstrap.specRestartRecoverAt`): the first case's proof with `bootstrapBackend`'s recovery arm (the skip arm excluded
by `i < σ.b`), the rest at `(σ, j, Ls, Ds)` with `j` the files' base index, and the snapshot database's taker's `R'`
given back. -/
theorem bootstrap.wp_proofRestartRecoverAt (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (nt : Bool) {X : Type u} (Ph : X → GoString → IProp GF) (Tk : X → w64 → IProp GF)
    (rdOk : Bool → Prop)
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hBack : ∀ x (rd : Bool), rdOk rd → bootstrapBackend.specRestartAt (GF := GF) (hG := hG) nt Fw (Ph x) (Tk x) rd)
    (hWD : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hBW : bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG))
    (hBWT : nt = false → bootstrapWALFromSnapshot.specTorn (GF := GF) (hG := hG))
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG))
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG))
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hReo : wal.Reopen.specSrv.law (GF := GF) (hG := hG))
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hUint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)) :
    bootstrap.specRestartRecoverAt (GF := GF) (hG := hG) nt Fw Ph Tk rdOk := by
  intro _ cfg U γ id N dir ps σ Hs i D j Ls Ds M R' a Rk γd img Rm Lk Ir rd C hFw hrd Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir HmD
    Hbeq Hpure
  obtain ⟨Hij, Hjb, -, Hrf, -, Hbb, Hb0, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, -, HDne, Hbnd⟩ := Hpure
  have Hjbase : j = σ.base.index' := by
    have : σ.b = uint.nat σ.base.index' := rfl
    simp only [uint.nat] at this Hjb
    word
  subst Hjbase
  have Hlt : uint.Z i < uint.Z σ.base.index' := by
    have : σ.b = uint.nat σ.base.index' := rfl
    simp only [uint.nat] at this Hij
    word
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by have := Hbnd; unfold backend.rdPoolN at this; omega⟩
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro #Hpkg #HpairD Himg #Hpair
  icases Himg with ⟨%γk, %A, %u, ⟨%Hk0, %HI, -, %HsvI⟩, -⟩
  wp_start as ⟨#Hzlg, Hfg, Hvoff, #Hro, Hrauth, HMc, ⟨⟨%cid, %Hadir, Hfw⟩, Hbf⟩, ⟨%qp, Harea⟩, #Htp, Hsh, Hdirs,
    Hsd, ⟨%x, #Hph, Htake⟩, HRk, Htok, HLB, HIr⟩
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %Hfacts⟩
  obtain ⟨Hia, Hca, Hpf⟩ := Hfacts
  have Hadir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := dataDir_len_of_walDir Hadir a.fits
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  have Hdne : a.dir ≠ [] := by rw [Hadir']; exact Hwne
  have Hcpos : 0 < σ.commit := by have := Hrf.2.2.1; omega
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hUint as %f0 -
    wp_apply hBytes as %hs -
    wp_apply hStr as %f1 -
    wp_apply hInt as %f2 -
    wp_apply hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  iunfold srvRestartDirs at Hdirs
  icases Hdirs with ⟨Hdd, Hmd⟩
  -- (2) `TouchDirAll(cfg.DataDir)`
  wp_apply (bootFs.restartDir_touch hTouch cfg.DataDir' cfg.Logger') $$ [Hdd] as %terr Ht
  · iframe Hdd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hdprobe, Hab1⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  -- (AR-10 graceful rows, 2026-12-03) the data directory back as a restart's `TouchDirAll` takes it, for `bootOkR`
  icases bootFs.restartDir_of_probe _ $$ [Hdprobe Hab1] with ⟨HrDd, Hab1⟩
  · iframe Hdprobe Hab1
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (bootFs.restartDir_touch hTouch (path.joinModel [cfg.DataDir', go!"member"]) cfg.Logger') $$ [Hmd]
    as %terr Ht
  · iframe Hmd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hmprobe, Hab2⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`, its restart arm
  have hSnapT := hSnap cfg (.restart γd img Rm C) Hlen trivial
  try simp only at hSnapT
  wp_apply hSnapT $$ [Hsd Hab1] as %ss ⟨#Hss, #Hsdo, HC⟩
  · iframe Hsd Hab1; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())`: `true`
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  have hExT := wal.Exist.wp_filesFw hEx Fw hFw a id cid σ Hs qp Hia Hcpos
  rw [Hadir'] at hExT
  wp_apply hExT $$ [Hfw Harea] as %hb ⟨%Hhb, Hfw, Harea⟩
  · iframe Hfw Harea
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())`: not `true`
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  have hUnT := wal.Unsaved.wp_filesFw hUn Fw hFw cfg.Logger' a id cid σ Hs qp Hia Hca Hcpos
  rw [Hadir'] at hUnT
  wp_apply hUnT $$ [Hfw Harea] as %ub %uerr ⟨%Hub, Hfw, Harea⟩
  · iframe Hfw Harea; try iframe #
  subst Hub
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hStr as %f1 -
      wp_apply hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hWarn
      · iexact Hzlg
      wp_join_done
  -- (12) `bootstrapBackend(cfg, true)`: the recovery arm (the backend behind the WAL's base)
  have Hms : metaIs Ds (σ.base.index', metaTermOf Ds) ∧ mvcc.svKeyOk Ds := ⟨imageRestAt_metaIs HI, HsvI⟩
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  wp_apply (hBack x rd hrd cfg N γ.cl a id cid σ Hs qp D (i, metaTermOf D) Ds (σ.base.index', metaTermOf Ds) R' Rk Lk Ir
      (fun _ _ => iprop(True)) Hlen Hcok Hwb Hdb (fun _ => ⟨HDne, Hwd, Hso⟩) bootQMono_true)
      $$ [Hfg Hvoff Hbf Hfw Harea Hsh HRk Htake HLB HIr HQt]
      as %bkl %berr Hb
  · iframe Hfg Hvoff Hbf Hfw Harea HLB HIr HQt; try iframe #
    isplitr
    · ipureintro
      exact ⟨Hadir', Hdne, Hia, Hca, Hpf, fun _ => Hso, HmD, rfl, fun _ => Hms⟩
    isplitr
    · icases HpairD with (%H0 | #Hp)
      · ileft; ipureintro; exact H0
      · iright; iexact Hp
    isplitl [Hsh]
    · iintro %_; iexact Hsh
    isplitr
    · imodintro; iintro %_
      icases Hpair with (%H0 | #Hp)
      · ileft; ipureintro; exact H0
      · iright; iexact Hp
    -- (S6) the torn input and the revival's take
    first
      | (isplitr; (· iintro !>; iexact Hph); isplitl [HRk]; (· iexact HRk); iexact Htake)
      | (isplitl [HRk]; (· iexact HRk); iexact Htake)
  icases Hb with (%Hne | Hb | Hto)
  rotate_right
  · -- (S6) the files torn (as the first case's)
    bootRestart_torn_tail
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  icases Hb with ⟨%Heq, Harea, Hfw, HRk, %bk, %γA, %cil, %d, %Dn, Hbk, %Hbk0, ⟨%co, Hsnap⟩, Hrows, Hnew, Hwbt, Hbr⟩
  subst Heq
  icases Hbr with (⟨%Hskip, -⟩ | ⟨%Hrec, HR', -⟩)
  · exfalso; obtain ⟨h, -, -⟩ := Hskip; (try simp only at h); word
  obtain ⟨-, hDn, Hm0eq⟩ := Hrec
  subst Dn
  obtain ⟨HbeEx, HbD⟩ := Hbk0
  have HbeT : bk.beExist' = true := by
    cases h : bk.beExist'
    · exact absurd (HbeEx h) HDne
    · rfl
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())`
  ihave Hfw := walFilesOpens_RT hFw a id cid σ Hs $$ Hfw
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  have hWDT := bootstrapWalDirWriteable.specAt_RT hWD a id cid σ Hs qp
  rw [Hadir'] at hWDT
  wp_apply hWDT $$ [Hfw Harea] as %werr ⟨#Hwe, Hfw, Harea⟩
  · iframe Hfw Harea; try iframe #
  cases werr with
  | ok wi =>
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
    rw [show (go!"cannot write to WAL directory: %w" : GoString) =
      go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
    wp_apply (hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
      $$ [$Hasl $Hwe'] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  | nil =>
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)`
  wp_apply hInfo
  · iexact Hzlg
  have Hle : uint.nat γA.m0.1 ≤ uint.nat σ.hs.Commit' := by
    rw [Hm0eq]; exact Hrf.2.2.1
  wp_apply (bootRestart.walFromSnap_wp hBW cfg bkl bk co a id cid σ Hs qp γA cil d γ.cl N Ds Hfnc
      Hcok.2.2.2.2.2.2.1 Hadir' Hdne Hle Lk Ir rd) $$ [Hbk Hsnap Hfw Harea Hrows Hnew]
    as %bwl %w %hp %esl %mp ⟨Hbw, Hbk, Hsnap, Hrows, Hnew, Harea, Hmp, Hhs, %σr, %esL, -, #Hesl, Hents, Hreo,
      %Hσr⟩
  · iframe Hbk Hsnap Hfw Harea Hrows Hnew; try iframe #
  icases bootBackendRowsRAt_pure cfg bk γA cil d γ.cl σ.hs.Term' Lk rd $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hInfo
  · iexact Hzlg
  have hClusT := hClus cfg bwl U bootRestart.anyNet prt (DFrac.own 1)
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) (DFrac.own 1) (snapshotMetadata.mk id cid)
    (fun h => absurd h Hbwnn) (fun _ => rfl)
  simp only [Hbwnn, ↓reduceIte] at hClusT
  wp_apply hClusT $$ [Hmprobe Hbw Hmp] as %c %cerr ⟨Hbw, Hmp, Hc⟩
  · iframe Hmprobe Hbw Hmp; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (%Hne | ⟨%Heq, Hmprobe, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNew at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostK at Hnew
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be none) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hInfo
  · iexact Hzlg
  have hStorT := bootstrapStorage.spec_restart hStor a cfg bkl bwl c bc (DFrac.own 1) (DFrac.own 1) cid Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)`, its restart arm
  -- (G12b) the bootstrap log inside the snapshot: `bootLen ≤ σ.b`, through G12c's equation
  -- (F12, 2026-12-10, #84 7579604207) the image's tracked membership buckets are the rest model's, which are an image
  -- of its members (the contract's premise, beside the cluster version's)
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P Ds))
      (restModel (W64 0) γ.boot Ls).mem := by
    have h := image_clusterImageOk d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (by rw [Hk0]; exact Hcv.2)
    rw [Hk0] at h; exact h
  iunfold bootBackendNew at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hFinT := hFin cfg U c sl bc (bootstrappedStorage.mk bkl bwl) bk
      (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Ds (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModel (W64 0) γ.boot Ls).mem (membership.memUrls (restModel (W64 0) γ.boot Ls).mem) none (fun h => nomatch h) (fun _ => ⟨HbeT, Himgok, membership.memUrlsOk_self _, membership.memUrls_ne_none _ _ (restModel_local_size ps γ.boot Ls id Hst Hlog Hidps).1,
        (restModel_local_size ps γ.boot Ls id Hst Hlog Hidps).2, Hvot⟩)
      Hbe1 HbeM HbeR HbeC
  simp only [↓reduceIte, ← backend.newPostK_eq] at hFinT
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
  rw [imageRestAt_withMemBkts HI] at *
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootNewPostIn at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be none) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).bk) (fun hv => by
    have h := image_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat σ.base.index') γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) the snapshot's conf state from the backend's members
  icases snapCC_meta_open bk.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (bk.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (bootRestart.confState_wp hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Ds (membersDecode_rbData_of_image d HI) HbeM HbeR)
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  -- the new conf state into the snapshot's metadata
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  -- the log line
  wp_apply (hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hUint64 as %f0 -
  wp_apply (hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc bk.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp : IProp GF)
    $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hInfo
  · iexact Hzlg
  icases walReopened_ents a inj id cid w σ Hs (basePair σ) σr $$ Hreo with ⟨Hreo, %Hwe⟩
  obtain ⟨Hw, cut, hW, hrd⟩ := Hwe
  ihave Hez := entsPtsZ_of_walEntsIn esl esL Hw cut (basePair σ) σr σ hW hrd Hσr.2 $$ [Hesl Hents]
  · iframe Hents; iexact Hesl
  have hRaftT := hRaft cfg U c bwl bc (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp)
    (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (snapshotMetadata.mk id cid) σ cc.model (DFrac.own 1)
    DFrac.discard (by intro h; cases h)
  simp only [↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hmp Hsa Hhs Hez] as %rl ⟨Hbw, %bv, Hr, Hraft, Hmp, -, -⟩
  · iframe Hbw Hmp Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · rw [Hid]; exact HidOk.1
      · rw [Hid]; exact HidOk.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  -- the record, and `bootOkR` from its parts
  have hpe : ps = bootGo.ps U cfg.InitialClusterToken' := Hvs.symm.trans Hvsb
  have hsort : membership.idsSorted (restModel (W64 0) γ.boot Ls).mem ps :=
    restMem_idsSorted γ.boot Ls ps Hst Hlog Hpsnd (by
      rw [hpe]; exact bootGo.ps_lt U _ (by rw [← hpe]; exact Hpsnd))
  have hcs : v3ConfStateIs Ds cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys Ds (backend.rbData d.P Ds) (membersDecode_rbData_of_image d HI)
      (rbData_members d Ds) keys Hkeys Hknd
  -- (AR-10 graceful, 2026-12-03; until then from the premise `M = ∅`) the rebuilt storage's own cell is none of
  -- the registered storages' (`bootRaftBuiltR_fresh`)
  icases bootRaftBuiltR_fresh M _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  -- (AR-10 graceful rows, 2026-12-03) the member directory back too: `bootOkR`'s `srvRestartDirs`
  icases bootFs.restartDir_of_probe _ $$ [Hmprobe Hab2] with ⟨HrDm, -⟩
  · iframe Hmprobe Hab2
  ihave HrDirs : srvRestartDirs (GF := GF) cfg.DataDir' $$ [HrDd HrDm]
  · iunfold srvRestartDirs; iframe HrDd HrDm
  -- (F12 (A3), 2026-12-10) past the boot log (G12b), the applied prefix is the whole boot log (`restModelAt_min_full`)
  have Hbfull : γ.boot.length ≤ uint.nat σ.base.index' := by
    have := Hbb; unfold StorContents.b at this; omega
  have Hmfull := restModelAt_min_full (W64 0) γ.boot (uint.nat σ.base.index') Ls Hbfull
  have Hpfull := take_min_full ps (uint.nat σ.base.index') γ.boot.length Hlog.1.symm Hbfull
  have hsort' : membership.idsSorted
      (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem
      (ps.take (min (uint.nat σ.base.index') γ.boot.length)) := by
    rw [Hmfull, Hpfull]; exact hsort
  have hdir' : ∀ f ∈ ps.take (min (uint.nat σ.base.index') γ.boot.length),
      ((restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem.lookup f).map
        apply.MemberM.peerURLs = some (dir f) := by
    rw [Hmfull, Hpfull]; exact restMem_dir γ.boot Ls ps dir Hst Hdir
  ihave Hdone : bootClusterDoneR (GF := GF) bc.cl' d.be cid
      (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem (membership.memUrls (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem)
      (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).bk $$ [Hdone]
  · rw [Hmfull]; iexact Hdone
  ihave Hok := bootRestart.okR hReo hRows cfg γ id N dir σ Hs σ.base.index' Ls Ds M _ _ (bootstrappedStorage.mk bkl bwl) bk
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) bc bv γA cil d cid cc.model ps a (basePair σ) σr
    qp Hadir' Hrf Hia Hca hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort' hdir'
    (memUrls_dir_of_sorted _ _ dir hsort' hdir') (by rw [Hmfull]; funext k; exact Hst k) Hbcid Hbcrm
    hcs HbD (by rw [Hm0eq]) Lk Ir rd $$ [«$r0» Hs Hbk Hbw Hc Hr Hreo Harea Hraft Hrauth Hdone Hrows Hnew Hck HrDirs]
  · iframe «$r0» Hs Hbk Hbw Hc Hr Hreo Harea Hraft Hrauth Hdone Hrows Hnew Hck HrDirs; iframe Hss
    iexact HprtOk
  imod Hok
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  iframe Hok HR' HMc HRk Hsdo HC

/-- **The core at the files not torn** (`walFilesR`), and the read mode `true`, from `bootstrapBackend.specRestartR`. -/
theorem bootstrap.wp_proofRestartBranch
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hBack : bootstrapBackend.specRestartR (GF := GF) (hG := hG))
    (hWD : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hBW : bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG))
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG))
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG))
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hReo : wal.Reopen.specSrv.law (GF := GF) (hG := hG))
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hUint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)) :
    bootstrap.specRestartBranch (GF := GF) (hG := hG) :=
  bootstrap.wp_proofRestartBranchAt walFilesR true (X := Unit) (fun _ _ => iprop(True)) (fun _ _ => iprop(False))
    (fun rd => rd = true) hTouch hSnap hEx hUn (fun _ _ h => by subst h; exact hBack) hWD hBW (fun h => nomatch h) hClus hStor hFin hBCS hGI hGT hCSS hRaft hReo hRows hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hInfo hUint hUint64 hStr hInt hErr hWrap

/-- **The core's first case at the files maybe torn** (`walFilesRT`). (S6, 2026-12-03) From
`bootstrapBackend.specRestartT` (in place of `bootstrapBackend.tornObl`) and `bootstrapWALFromSnapshot.specTorn`
(step 16 on the torn files). -/
theorem bootstrap.wp_proofRestartBranchT
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hBack : bootstrapBackend.specRestartT (GF := GF) (hG := hG))
    (hWD : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hBW : bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG))
    (hBWT : bootstrapWALFromSnapshot.specTorn (GF := GF) (hG := hG))
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG))
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG))
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hReo : wal.Reopen.specSrv.law (GF := GF) (hG := hG))
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hUint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)) :
    bootstrap.specRestartBranchT (GF := GF) (hG := hG) :=
  bootstrap.wp_proofRestartBranchAt walFilesRT false
    (X := GName × (w64 → backend.Data → IProp GF) × (w64 → IProp GF))
    (fun x dd => snapDirInvB (config.snapDirOf dd) x.1 x.2.1 x.2.2) (fun x => snapSaved x.1)
    (fun _ => True) hTouch hSnap hEx hUn (fun x rd _ => hBack x.1 x.2.1 x.2.2 rd) hWD hBW (fun _ => hBWT) hClus hStor hFin hBCS hGI hGT hCSS hRaft hReo hRows hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hInfo hUint hUint64 hStr hInt hErr hWrap


/-- **The core's second case at the files not torn** (`walFilesR`), from `bootstrapBackend`'s spec. -/
theorem bootstrap.wp_proofRestartRecover
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hBack : bootstrapBackend.specRestartR (GF := GF) (hG := hG))
    (hWD : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hBW : bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG))
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG))
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG))
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hReo : wal.Reopen.specSrv.law (GF := GF) (hG := hG))
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hUint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)) :
    bootstrap.specRestartRecover (GF := GF) (hG := hG) :=
  bootstrap.wp_proofRestartRecoverAt walFilesR true (X := Unit) (fun _ _ => iprop(True)) (fun _ _ => iprop(False))
    (fun rd => rd = true) hTouch hSnap hEx hUn (fun _ _ h => by subst h; exact hBack) hWD hBW (fun h => nomatch h) hClus hStor hFin hBCS hGI hGT hCSS hRaft hReo hRows hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hInfo hUint hUint64 hStr hInt hErr hWrap


/-- **The core's second case at the files maybe torn** (`walFilesRT`). (S6, 2026-12-03) From
`bootstrapBackend.specRestartT` (in place of `bootstrapBackend.tornObl`) and `bootstrapWALFromSnapshot.specTorn`. -/
theorem bootstrap.wp_proofRestartRecoverT
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hBack : bootstrapBackend.specRestartT (GF := GF) (hG := hG))
    (hWD : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hBW : bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG))
    (hBWT : bootstrapWALFromSnapshot.specTorn (GF := GF) (hG := hG))
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG))
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG))
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hReo : wal.Reopen.specSrv.law (GF := GF) (hG := hG))
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hUint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)) :
    bootstrap.specRestartRecoverT (GF := GF) (hG := hG) :=
  bootstrap.wp_proofRestartRecoverAt walFilesRT false
    (X := GName × (w64 → backend.Data → IProp GF) × (w64 → IProp GF))
    (fun x dd => snapDirInvB (config.snapDirOf dd) x.1 x.2.1 x.2.2) (fun x => snapSaved x.1)
    (fun _ => True) hTouch hSnap hEx hUn (fun x rd _ => hBack x.1 x.2.1 x.2.2 rd) hWD hBW (fun _ => hBWT) hClus hStor hFin hBCS hGI hGT hCSS hRaft hReo hRows hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hInfo hUint hUint64 hStr hInt hErr hWrap

/-- (bootstrap restart S5, 2026-12-03, twelfth session) **The crash contract from the core's two cases** at the crash
contract's files (`walFilesRT`): `bootstrapCrashContract_of_core`, stated as `bootstrap.specCrashContract` for the
server's link (`wp_bootstrapCrashContract`, over `wp_bootstrapRestartBranchT` and `wp_bootstrapRestartRecoverT`). -/
theorem bootstrap.wp_proofCrashContract
    (hk : bootstrap.specRestartBranchT (GF := GF) (hG := hG))
    (hr : bootstrap.specRestartRecoverT (GF := GF) (hG := hG)) :
    bootstrap.specCrashContract (GF := GF) (hG := hG) := by
  intro _ cfg U γ id N dir ps Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir
  exact bootstrapCrashContract_of_core hk hr cfg U γ id N dir ps Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir


/-- (AR-10 graceful, 2026-12-04) **The initial cluster's peers as the restart's core takes them**, from
`bootGo.initMapOk`: distinct, none `0`, and each one's entry in the members map at its directory's peer URLs. -/
theorem bootGo.restartNamesOk [GooseExts] (U : BootURLs) (t : GoString) (h : bootGo.initMapOk U t) :
    (bootGo.ps U t).Nodup ∧ W64 0 ∉ bootGo.ps U t ∧
    ∀ f ∈ bootGo.ps U t, ((bootGo.memMap U t).lookup f).map apply.MemberM.peerURLs = some (bootGo.dir U t f) := by
  have hp : (bootGo.members U t).Perm (U.initMap.domList.map (bootGo.memberOf U t)) := by
    unfold bootGo.members; exact List.mergeSort_perm _ _
  have hpm : (bootGo.ps U t).Perm (U.initMap.domList.map (fun k => (bootGo.memberOf U t k).id)) := by
    have := hp.map (·.id)
    unfold bootGo.ps
    simpa [List.map_map, Function.comp_def] using this
  have hnd : (bootGo.ps U t).Nodup := hpm.nodup_iff.2 h.1
  refine ⟨hnd, fun h0 => h.2.1 (hpm.mem_iff.1 h0), ?_⟩
  intro f hf
  have hf' : f ∈ (bootGo.members U t).map (·.id) := hf
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hf'
  have hlk := bootGo.memMap_lookup U t hnd m hm
  have hnd' : ((bootGo.members U t).map (·.id)).Nodup := hnd
  cases hfx : (bootGo.members U t).find? (fun m' => decide (m'.id = m.id)) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hfx m hm
    simp at this
  | some m' =>
    have hm' := List.mem_of_find?_eq_some hfx
    have hid := List.find?_some hfx
    have hinj : ∀ (l : List apply.MemberM), (l.map (·.id)).Nodup → ∀ a b, a ∈ l → b ∈ l → a.id = b.id → a = b := by
      intro l
      induction l with
      | nil => intro _ a _ ha; simp at ha
      | cons x xs ih =>
        intro h a b ha hb he
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
        rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · exact absurd ⟨b, hb', he.symm⟩ h.1
        · exact absurd ⟨a, ha', he⟩ h.1
        · exact ih h.2 a b ha' hb' he
    have heq : m' = m := hinj _ hnd' m' m hm' hm (by simpa using hid)
    subst heq
    unfold bootGo.dir
    simp only [hfx]
    exact congrArg (Option.map apply.MemberM.peerURLs) hlk

/-- (AR-10 graceful, 2026-12-04) **`bootstrap.specRestart` from the core's two cases** at the files maybe torn
(`bootstrapRestartContract_of_core`), stated as `bootstrap.specRestartContract` for the server's link
(`wp_bootstrapRestartContract`, over `wp_bootstrapRestartBranchT` and `wp_bootstrapRestartRecoverT`): the core's
premises on the raft names from `bootstrap.specRestart`'s (`bootGo.restartNamesOk`, `srvBootLogOk_of_BootLog`). -/
theorem bootstrap.wp_proofRestartContract
    (hk : bootstrap.specRestartBranchT (GF := GF) (hG := hG))
    (hr : bootstrap.specRestartRecoverT (GF := GF) (hG := hG)) :
    bootstrap.specRestartContract (GF := GF) (hG := hG) := by
  intro _ _ cfg U γ N _ hidr _ _ _ hiok hvs hlog hmem hid
  obtain ⟨hnd, h0, hdir⟩ := bootGo.restartNamesOk U cfg.InitialClusterToken' hiok
  obtain ⟨bl, hbl, hboot⟩ := hlog
  exact bootstrapRestartContract_of_core hk hr cfg U γ (bootGo.id cfg U) N (bootGo.dir U cfg.InitialClusterToken')
    (bootGo.ps U cfg.InitialClusterToken') hvs hvs (List.ne_nil_of_mem hid) hnd h0 hid
    (by rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hbl) rfl hidr (fun f hf => by rw [hmem]; exact hdir f hf)

/-- (2026-12-28) **`bootstrap` at a graceful restart, from the core's two cases** at the files not torn and the read mode
`true` (`bootstrapGracefulContract_of_core`), for the server's link: the core's premises on the raft names as
`bootstrap.wp_proofRestartContract`'s. -/
theorem bootstrap.wp_proofRestartGraceful
    (hk : bootstrap.specRestartBranch (GF := GF) (hG := hG))
    (hr : bootstrap.specRestartRecover (GF := GF) (hG := hG)) :
    bootstrap.specRestartGraceful (GF := GF) (hG := hG) := by
  intro _ _ cfg U γ N _ hidr _ _ _ hiok hvs hlog hmem hid
  obtain ⟨hnd, h0, hdir⟩ := bootGo.restartNamesOk U cfg.InitialClusterToken' hiok
  obtain ⟨bl, hbl, hboot⟩ := hlog
  exact bootstrapGracefulContract_of_core hk hr cfg U γ (bootGo.id cfg U) N (bootGo.dir U cfg.InitialClusterToken')
    (bootGo.ps U cfg.InitialClusterToken') hvs hvs (List.ne_nil_of_mem hid) hnd h0 hid
    (by rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hbl) rfl hidr (fun f hf => by rw [hmem]; exact hdir f hf)

end proof

end EtcdGrove
end Perennial

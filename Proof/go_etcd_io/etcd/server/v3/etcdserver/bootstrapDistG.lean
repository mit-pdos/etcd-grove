/- Lean-first (no Rocq counterpart).

**`bootstrap(cfg)` at a plain first start over a first start's leftovers** (#85 route A, steps A2/A3, 2026-12-10):
`bootstrap.specDist` (the statement of the interim axiom `bootstrap.wp_proof_dist`, `bootstrapDist.lean`) proved over
the callees of `bootstrap.wp_proof` (`bootstrap.lean`) and the leftovers' laws of `BootLeftLaws.lean`
(`bootLeft.fs.law`). Not linked: an unlinked theorem for the lead's link section (#85 A1).

The proof is `bootstrap.wp_proof`'s, but the file system's steps go through `bootLeft.fs.law`'s laws (on
`wal.bootResLeftD cfg` in place of `wal.bootRes cfg`), `bootstrapSnapshot` and `bootstrapBackend` through
`bootLeft.snap.law` and `bootLeft.backend.law`, and the blank-WAL branch (`bootstrap.go:78-100`: `wal.Unsaved`,
`removeBackendDurably`, `wal.Discard`, or the `haveWAL` path ending in `Fatal`) is ported from
`robust/BootFirstG.lean`'s `bootstrap.wp_firstG`. Of `specDist`'s pre, the round-tripper contract `bootRTOk` is not
used (the pre's `∃ H, bootNetOk H cfg U` is what `bootstrapCluster` takes), nor are the shape premises (the size bound,
the member's own entry, one client URL) but the first, one peer URL per entry: at this member's entry it is
`bootstrapCluster.spec true`'s premise (#85 A10, 2026-12-10: `VerifyBootstrap` calls `advertiseMatchesCluster` through
its corrected `specOne`, coordinator-E #85 7589218584 (c)). Instance context: `specDist`'s own (`HasExt
netExt`, `HasExt reflectExt`, `MemStorReg GF`), nothing more.

`bootstrap.wp_proof_distG2`: the same over the callees' specs, `bootLeft.fs.law` discharged
(`bootLeft.fs_law_holds`, `BootLeftFsHolds.lean`) but for the environment premise `bootFs.fsCtx.law` and the open
laws `bootLeft.touchMS.law`, `bootLeft.snapS.law`, `bootLeft.dbInit.law`.

`bootstrap.wp_proof_distG3`: `distG2` with `bootLeft.touchMS.law` discharged (`bootLeft.touchMS_law_holds`,
`BootLeftTouchMS.lean`). `bootLeft.snapS.law` stays a hypothesis: at a found snapshot directory `snap.snapDirOwn`'s
name-length fact is not derivable from `snapLeft` (#85, bdA3's report).

`bootstrap.wp_proof_distG4`: `distG3` with `bootLeft.snapS.law` discharged (`bootLeft.snapS_law_holds`,
`BootLeftSnapS.lean`, from `bootstrapSnapshot.spec`; `snapLeft` gained the name-length and index-name facts, #85
coordinator-E 7589083034, 7590110267): over the callees' specs, the environment premise `bootFs.fsCtx.law` and
`bootLeft.dbInit.law`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapDist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftFsHolds
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftTouchMS
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftSnapS
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftDbInit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRaft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__MemberDir
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__PeerDialTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NewRoundTripper
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Uint
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Error
public import Spec.fmt.ErrorfWrap

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrap.specDist` over `bootstrap.wp_proof`'s callees and the leftovers' laws** (see the file header). -/
theorem bootstrap.wp_proof_distG [π : Net.NetProtoGS]
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG) true)
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.specFirst (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG))
    (hFs : bootLeft.fs.law (GF := GF) (hG := hG)) :
    bootstrap.specDist (GF := GF) (hG := hG) := by
  have hClus := bootstrapCluster.spec_fresh_one hClus
  have hStor := bootstrapStorage.spec_freshU hStor
  have hRaft := bootstrapRaft.spec_fresh hRaft
  intro _ _ cfg U γ N Lk Ir Hone1 _ _ _ Hnf Hidr Hune HU Hfips HiOk Hvs Hlog Hmem
  wp_start as ⟨-, #Hpkg, %Hpure, #Hzlg, Hfg, Hvoff, #Hro, Hrauth, Hres, #Htp, HLB, HIr, #Hnet⟩
  icases Hnet with ⟨%Hn, #Hnet⟩
  obtain ⟨Hcok, Hfresh, Hwb, Hdb⟩ := Hpure
  have Hfits : Fs.DirFits cfg.DataDir' := Hfresh.2.2.2
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := by have := Hfits.1; omega
  -- the leftovers' laws, at some intermediate resources
  obtain ⟨ρ, κ, Fw, Fsn, Fx0, Ft, Fu, Fv, Fh, Fe, Fx, Fh1, Fh2, hTD, hTM, hP, hBk⟩ :=
    hFs cfg N γ.cl Lk Ir Hnf Hlen Hfits Hcok Hwb Hdb
  -- the WAL directory the member's (`wal.bootResLeftD`'s pure part)
  iunfold wal.bootResLeftD at Hres
  icases Hres with ⟨%Hwd, Hres⟩
  ihave Hres : wal.bootResLeftD (GF := GF) cfg $$ [Hres]
  · iunfold wal.bootResLeftD; iframe Hres; ipureintro; exact Hwd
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
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩⟩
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
  -- `TouchDirAll(cfg.DataDir)`
  wp_apply (hTD cfg.Logger') $$ [Hres] as %terr Ht
  · iframe Hres; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hres⟩)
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
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- `TouchDirAll(cfg.MemberDir())`
  wp_apply (hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (hTM cfg.Logger') $$ [Hres] as %terr Ht
  · iframe Hres; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, %p, HFw, HFsn⟩)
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
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  obtain ⟨hSS, hEx, hUn, hHB, hDW, hTorn, hRm, hDis⟩ := hP p
  wp_auto

  -- `bootstrapSnapshot(cfg)`
  wp_apply hSS $$ [HFsn] as %ss ⟨#Hss, Hsfree, Hsdo, HrDirs, HFx0⟩
  · iframe HFsn; try iframe #
  -- `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `wal.Exist(cfg.WALDir())`
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply hEx $$ [HFw HFx0] as %hb Hex
  · iframe HFw HFx0; try iframe #
  icases Hex with (⟨%Hb, Hwp, HFx⟩ | ⟨%Hb, HFt⟩)
  rotate_left
  · -- a blank WAL: `Unsaved` → `true`, `removeBackendDurably`, `Discard` (bootstrap.go:78-100)
    subst Hb
    wp_auto
    wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
    · iframe DedicatedWALDirF
    wp_apply hUn $$ [HFt] as %ub %uerr Hu
    · iframe HFt; try iframe #
    icases Hu with (⟨%Hub, HFu⟩ | Hhe)
    rotate_right
    · -- WT-1 (`(false, nil)`) or an error (#92 7563477428): Go keeps the WAL, the `haveWAL` path, which does not
      -- return
      ihave Hhe : iprop(⌜ub = false ∨ uerr ≠ GoInterface.nil⌝ ∗ (Fh p ∨ Fe p)) $$ [Hhe]
      · icases Hhe with (⟨%Hub, HFh⟩ | ⟨%Hub, HFe⟩)
        · isplitr
          · ipureintro; exact Or.inl Hub.1
          ileft; iexact HFh
        · isplitr
          · ipureintro; exact Or.inr Hub
          iright; iexact HFe
      icases Hhe with ⟨%Hub, HFh⟩
      try wp_auto
      wp_join at next with [unsaved uerr]
      · cases uerr with
        | nil =>
          obtain rfl : ub = false := Hub.resolve_right (fun h => h rfl)
          wp_auto
          wp_join_done
        | ok ue =>
          wp_auto
          wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWDw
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
      wp_apply hHB $$ [HFh Hfg Hvoff HLB HIr] as %bkl %berr Hb
      · iunfold bootLeft.haveRes
        iframe HFh Hfg Hvoff HLB HIr; iframe #
      icases Hb with (%Hne | ⟨%Heq, HFh1⟩)
      · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
          cases berr with
          | nil => exact absurd rfl Hne
          | ok bi => exact ⟨bi, rfl⟩
        wp_auto
        iapply HΦ; ileft; ipureintro; exact Hne
      subst Heq
      wp_auto
      wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWDh
      · iframe DedicatedWALDirF
      wp_apply (hDW bkl) $$ [HFh1] as %werr ⟨#Hwe, HFh2⟩
      · iframe HFh1; try iframe #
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
        ileft; ipureintro; exact fun h => nomatch h
      | nil =>
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      wp_apply (hTorn bkl) $$ [HFh2] as %bw %e Hf
      · iframe HFh2; try iframe #
      iexfalso; iexact Hf
    obtain ⟨rfl, rfl⟩ := Hub
    wp_auto
    wp_apply hRm $$ [HFu] as %rerr Hr
    · iframe HFu; try iframe #
    icases Hr with (⟨%Hne, #Hre⟩ | ⟨%Heq, HFv⟩)
    · obtain ⟨ri, rfl⟩ : ∃ ri, rerr = GoInterface.ok ri := by
        cases rerr with
        | nil => exact absurd rfl Hne
        | ok ri => exact ⟨ri, rfl⟩
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_auto
      rw [show (go!"cannot remove the backend of an unsaved WAL: %w" : GoString) =
        go!"cannot remove the backend of an unsaved WAL: " ++ go!"%w" from rfl]
      wp_apply (hWrap go!"cannot remove the backend of an unsaved WAL: " _ ri (DFrac.own 1) (by decide))
        $$ [$Hasl $Hre] as %e0 -
      iapply HΦ
      ileft; ipureintro; exact fun h => nomatch h
    subst Heq
    wp_auto
    wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
    · iframe DedicatedWALDirF
    wp_apply hDis $$ [HFv] as %derr Hd
    · iframe HFv; try iframe #
    icases Hd with (⟨%Hne, #Hde⟩ | ⟨%Heq, Hwp, HFx⟩)
    · obtain ⟨di, rfl⟩ : ∃ di, derr = GoInterface.ok di := by
        cases derr with
        | nil => exact absurd rfl Hne
        | ok di => exact ⟨di, rfl⟩
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_auto
      rw [show (go!"cannot discard the unsaved WAL: %w" : GoString) =
        go!"cannot discard the unsaved WAL: " ++ go!"%w" from rfl]
      wp_apply (hWrap go!"cannot discard the unsaved WAL: " _ di (DFrac.own 1) (by decide))
        $$ [$Hasl $Hde] as %e0 -
      iapply HΦ
      ileft; ipureintro; exact fun h => nomatch h
    subst Heq
    wp_auto
    -- `bootstrapBackend(cfg, false)`: the open's input `Fx k` (`bootLeft.backend.law`)
    icases HFx with ⟨%k, HFx⟩
    wp_apply (hBk k) $$ [Hfg Hvoff HFx HLB HIr] as %bkl %berr Hb
    · iframe Hfg Hvoff HFx HLB HIr; iframe #
    icases Hb with (%Hne | ⟨%Hberr, %bk, %γA, %cil, %d, %D, Hbk, %Hbk0, Hrows, Hnew, Hwbt⟩)
    · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
        cases berr with
        | nil => exact absurd rfl Hne
        | ok bi => exact ⟨bi, rfl⟩
      wp_auto
      iapply HΦ; ileft; ipureintro; exact Hne
    subst Hberr
    wp_auto
    iunfold bootBackendRows at Hrows
    iNamed Hrows
    -- `bootstrapCluster(cfg, nil, prt)`
    wp_apply hInfo
    · iexact Hzlg
    wp_apply (hClus cfg U Hn prt Hfresh HU Hfips HiOk (fun hk => Nat.le_of_eq (Hone1 _ hk))) as %c %cerr Hc
    · iframe #
    icases Hc with (%Hne | ⟨%Heq, %bc, Hc, %Hbc, Hcb⟩)
    · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
        cases cerr with
        | nil => exact absurd rfl Hne
        | ok ci => exact ⟨ci, rfl⟩
      wp_auto
      iunfold bootBackendNew at Hnew
      iunfold backend.newPostK at Hnew
      iunfold backend.newPostKM at Hnew
      icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
      iunfold bootLeft at Hleft
      icases Hleft with ⟨-, Hopen⟩
      ipersist Hbk
      wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
        d.be none) $$ [Hopen]
      · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
      iapply HΦ; ileft; ipureintro; exact Hne
    subst Heq
    wp_auto
    -- `bootstrapStorage(cfg, backend, nil, cluster)`
    wp_apply hInfo
    · iexact Hzlg
    iunfold clusterBuilt at Hcb
    icases Hcb with ⟨%ms, %lgc, %rp, %dp, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
      Hrmm, Hdg, Hdgv, Hml, Hvc⟩
    wp_apply (hStor cfg bkl c bc (DFrac.own 1) (DFrac.own 1) (bootGo.cid U cfg.InitialClusterToken') Hnf)
      $$ [Hwp Hc Hcid] as %sl ⟨%sto, %bw, Hs, Hbw, %Hsto, Hwal, Hc, Hcid⟩
    · iframe Hwp Hc Hcid; iframe #
    -- `cluster.Finalize(cfg, s)`
    obtain ⟨hstob, hbwlg, hhw, hst, hents, hsnap, hmeta⟩ := Hsto
    iunfold bootBackendNew at Hnew
    ihave Hbk : (sto.backend' ↦ bk : IProp GF) $$ [Hbk]
    · rw [hstob]; iexact Hbk
    wp_apply (hFin cfg U c sl bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
        (DFrac.own 1) Hbc.2.2 HiOk Hbc.1 hhw Hbe.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1
        Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2)
      $$ [Hc Hs Hbk Hbw Hnew Hwbt Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc]
      as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, Hfin⟩
    · iframe Hc Hs Hbk Hbw Hnew Hwbt; iframe #
      iunfold clusterBuilt
      iexists ms, lgc, rp, dp
      iframe Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc Hlgok
    icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
    · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
        cases ferr with
        | nil => exact absurd rfl Hne
        | ok fi => exact ⟨fi, rfl⟩
      wp_auto
      iunfold backend.newPostK at Hnew
      iunfold backend.newPostKM at Hnew
      icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
      iunfold bootLeft at Hleft
      icases Hleft with ⟨-, Hopen⟩
      ihave Hbk : (bkl ↦ bk : IProp GF) $$ [Hbk]
      · rw [← hstob]; iexact Hbk
      ipersist Hbk
      wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
        d.be none) $$ [Hopen]
      · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
      iapply HΦ; ileft; ipureintro; exact Hne
    subst Heq
    wp_auto
    -- `bootstrapRaft(cfg, cluster, s.wal)`
    wp_apply hInfo
    · iexact Hzlg
    iunfold bootClusterDone at Hdone
    iNamed Hdone
    wp_apply (hRaft cfg U c sto.wal' bc bw (DFrac.own 1) (DFrac.own 1) Hfresh.1 Hcok Hbc.2.2 Hidr Hune hhw hst
        hents hsnap) $$ [Hc Hbw Hrauth Hmem] as %rl ⟨%bv, Hr, Hraft, Hc, Hbw, Hmem⟩
    · iframe Hc Hbw Hrauth Hmem; iframe #
    -- the record, and `bootOk` from its parts
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    obtain ⟨bl, hB, hboot⟩ := Hlog
    have hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot := by
      rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hB
    ihave Hbk : (sto.backend' ↦ bk : IProp GF) $$ [Hbk]
    · iexact Hbk
    ihave Hwal : wal.bootOk cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' $$ [Hwal]
    · rw [← Hbc.1]; iexact Hwal
    iapply (bootOk_of_parts cfg U γ N _ _ sto bk bw bc bv γA cil d D Hvs hlog Hmem Hbc.2.2 Hbc.1
      Hbc.2.1 Hbk0.2 (Lk := Lk) (Ir := Ir))
    isplitl [«$r0»]
    · iexact «$r0»
    isplitl [Hs]
    · iexact Hs
    isplitl [Hbk]
    · iexact Hbk
    isplitl [Hbw]
    · iexact Hbw
    isplitl [Hc]
    · iexact Hc
    isplitl [Hr]
    · iexact Hr
    isplitr
    · iexact HprtOk
    isplitl [Hwal]
    · iexact Hwal
    isplitr
    · iexact Hss
    isplitl [Hsdo]
    · iexact Hsdo
    isplitl [Hsfree]
    · iexact Hsfree
    isplitl [Hraft]
    · iexact Hraft
    isplitl [Hvcn HclBe Hmem]
    · iunfold bootClusterDone
      iframe Hvcn HclBe Hmem Hcl Hrc Hrcd Hcid Hclg Hmembers
      try (ipureintro; exact Hclnn)
    isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
    · iunfold bootBackendRows
      iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HmetaSnap HhkAt Hbfile
      ipureintro; exact ⟨Hci, HγB, Hbe⟩
    isplitl [Hnew]
    · iunfold bootBackendNew
      iexact Hnew
    -- (AR-10 graceful rows, 2026-12-03) the data and member directories (`bootstrapSnapshot`'s, of
    -- `bootFs.touchMember.law`'s data directory's leftover)
    iexact HrDirs
  subst Hb
  wp_auto
  -- `bootstrapBackend(cfg, false)`: the open's input `Fx k` (`bootLeft.backend.law`)
  icases HFx with ⟨%k, HFx⟩
  wp_apply (hBk k) $$ [Hfg Hvoff HFx HLB HIr] as %bkl %berr Hb
  · iframe Hfg Hvoff HFx HLB HIr; iframe #
  icases Hb with (%Hne | ⟨%Hberr, %bk, %γA, %cil, %d, %D, Hbk, %Hbk0, Hrows, Hnew, Hwbt⟩)
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; ileft; ipureintro; exact Hne
  subst Hberr
  wp_auto
  iunfold bootBackendRows at Hrows
  iNamed Hrows
  -- `bootstrapCluster(cfg, nil, prt)`
  wp_apply hInfo
  · iexact Hzlg
  wp_apply (hClus cfg U Hn prt Hfresh HU Hfips HiOk (fun hk => Nat.le_of_eq (Hone1 _ hk))) as %c %cerr Hc
  · iframe #
  icases Hc with (%Hne | ⟨%Heq, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNew at Hnew
    iunfold backend.newPostK at Hnew
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
      d.be none) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
    iapply HΦ; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `bootstrapStorage(cfg, backend, nil, cluster)`
  wp_apply hInfo
  · iexact Hzlg
  iunfold clusterBuilt at Hcb
  icases Hcb with ⟨%ms, %lgc, %rp, %dp, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
    Hrmm, Hdg, Hdgv, Hml, Hvc⟩
  wp_apply (hStor cfg bkl c bc (DFrac.own 1) (DFrac.own 1) (bootGo.cid U cfg.InitialClusterToken') Hnf)
    $$ [Hwp Hc Hcid] as %sl ⟨%sto, %bw, Hs, Hbw, %Hsto, Hwal, Hc, Hcid⟩
  · iframe Hwp Hc Hcid; iframe #
  -- `cluster.Finalize(cfg, s)`
  obtain ⟨hstob, hbwlg, hhw, hst, hents, hsnap, hmeta⟩ := Hsto
  iunfold bootBackendNew at Hnew
  ihave Hbk : (sto.backend' ↦ bk : IProp GF) $$ [Hbk]
  · rw [hstob]; iexact Hbk
  wp_apply (hFin cfg U c sl bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) Hbc.2.2 HiOk Hbc.1 hhw Hbe.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.1 Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1
      Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2)
    $$ [Hc Hs Hbk Hbw Hnew Hwbt Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc]
    as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt; iframe #
    iunfold clusterBuilt
    iexists ms, lgc, rp, dp
    iframe Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc Hlgok
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold backend.newPostK at Hnew
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ihave Hbk : (bkl ↦ bk : IProp GF) $$ [Hbk]
    · rw [← hstob]; iexact Hbk
    ipersist Hbk
    wp_apply (hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
      d.be none) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe.1
    iapply HΦ; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hInfo
  · iexact Hzlg
  iunfold bootClusterDone at Hdone
  iNamed Hdone
  wp_apply (hRaft cfg U c sto.wal' bc bw (DFrac.own 1) (DFrac.own 1) Hfresh.1 Hcok Hbc.2.2 Hidr Hune hhw hst
      hents hsnap) $$ [Hc Hbw Hrauth Hmem] as %rl ⟨%bv, Hr, Hraft, Hc, Hbw, Hmem⟩
  · iframe Hc Hbw Hrauth Hmem; iframe #
  -- the record, and `bootOk` from its parts
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  obtain ⟨bl, hB, hboot⟩ := Hlog
  have hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot := by
    rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hB
  ihave Hbk : (sto.backend' ↦ bk : IProp GF) $$ [Hbk]
  · iexact Hbk
  ihave Hwal : wal.bootOk cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' $$ [Hwal]
  · rw [← Hbc.1]; iexact Hwal
  iapply (bootOk_of_parts cfg U γ N _ _ sto bk bw bc bv γA cil d D Hvs hlog Hmem Hbc.2.2 Hbc.1
    Hbc.2.1 Hbk0.2 (Lk := Lk) (Ir := Ir))
  isplitl [«$r0»]
  · iexact «$r0»
  isplitl [Hs]
  · iexact Hs
  isplitl [Hbk]
  · iexact Hbk
  isplitl [Hbw]
  · iexact Hbw
  isplitl [Hc]
  · iexact Hc
  isplitl [Hr]
  · iexact Hr
  isplitr
  · iexact HprtOk
  isplitl [Hwal]
  · iexact Hwal
  isplitr
  · iexact Hss
  isplitl [Hsdo]
  · iexact Hsdo
  isplitl [Hsfree]
  · iexact Hsfree
  isplitl [Hraft]
  · iexact Hraft
  isplitl [Hvcn HclBe Hmem]
  · iunfold bootClusterDone
    iframe Hvcn HclBe Hmem Hcl Hrc Hrcd Hcid Hclg Hmembers
    try (ipureintro; exact Hclnn)
  isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRows
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  isplitl [Hnew]
  · iunfold bootBackendNew
    iexact Hnew
  -- (AR-10 graceful rows, 2026-12-03) the data and member directories (`bootstrapSnapshot`'s, of
  -- `bootFs.touchMember.law`'s data directory's leftover)
  iexact HrDirs

/-- **`bootstrap.specDist` over the callees' specs and the open laws** (`bootstrap.wp_proof_distG` with
`bootLeft.fs_law_holds`; see the file header). -/
theorem bootstrap.wp_proof_distG2 [π : Net.NetProtoGS] [go.BasicIntoValInj]
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG) true)
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.specFirst (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG))
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hB : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (hTM : bootLeft.touchMS.law (GF := GF) (hG := hG))
    (hSn : bootLeft.snapS.law (GF := GF) (hG := hG))
    (hDb : bootLeft.dbInit.law (GF := GF) (hG := hG))
    (hW : bootLeft.haveWALD.law (GF := GF) (hG := hG)) :
    bootstrap.specDist (GF := GF) (hG := hG) :=
  bootstrap.wp_proof_distG hClus hStor hFin hRaft hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hErr hInfo hUint
    hStr hInt hWrap (bootLeft.fs_law_holds hT hE hUn hDis hRm hB hExH hC hTM hSn hDb hW)

/-- **`bootstrap.specDist` with `bootLeft.touchMS.law` discharged** (`bootstrap.wp_proof_distG2` with
`bootLeft.touchMS_law_holds`; see the file header). -/
theorem bootstrap.wp_proof_distG3 [π : Net.NetProtoGS] [go.BasicIntoValInj]
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG) true)
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.specFirst (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG))
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hB : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (hSn : bootLeft.snapS.law (GF := GF) (hG := hG))
    (hDb : bootLeft.dbInit.law (GF := GF) (hG := hG))
    (hW : bootLeft.haveWALD.law (GF := GF) (hG := hG)) :
    bootstrap.specDist (GF := GF) (hG := hG) :=
  bootstrap.wp_proof_distG2 hClus hStor hFin hRaft hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hErr hInfo hUint
    hStr hInt hWrap hT hE hUn hDis hRm hB hExH hC (bootLeft.touchMS_law_holds hT) hSn hDb hW

/-- **`bootstrap.specDist` with `bootLeft.snapS.law` discharged** (`bootstrap.wp_proof_distG3` with
`bootLeft.snapS_law_holds`; see the file header): the callees' specs, `bootFs.fsCtx.law` and `bootLeft.dbInit.law`. -/
theorem bootstrap.wp_proof_distG4 [π : Net.NetProtoGS] [go.BasicIntoValInj]
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG) true)
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.specFirst (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG))
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hB : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (hDb : bootLeft.dbInit.law (GF := GF) (hG := hG))
    (hW : bootLeft.haveWALD.law (GF := GF) (hG := hG)) :
    bootstrap.specDist (GF := GF) (hG := hG) :=
  bootstrap.wp_proof_distG3 hClus hStor hFin hRaft hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hErr hInfo hUint
    hStr hInt hWrap hT hE hUn hDis hRm hB hExH hC (bootLeft.snapS_law_holds hSnap) hDb hW

/-- **`bootstrap.specDist` over callee specs, the environment's `bootFs.fsCtx.law` and case (D)'s open
`bootLeft.haveWALD.law`** (#85 route A): `distG4` with `bootLeft.dbInit.law` discharged (`bootLeft.dbInit_law_holds`,
bdD2, A4 R2). (F12 (D1), 2026-12-10, bdD3) `memberAreasLeft`'s case (D) (`walAreaTornA`) goes through
`BootLeftTornD.lean`; its `haveWAL` path is the hypothesis `hW` (`bootLeft.haveWALD.law`'s docstring: not provable at
(D)'s current data side). -/
theorem bootstrap.wp_proof_distG5 [π : Net.NetProtoGS] [go.BasicIntoValInj]
    (hClus : bootstrapCluster.spec (GF := GF) (hG := hG) true)
    (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (hFin : bootstrappedCluster.Finalize.specFirst (GF := GF) (hG := hG))
    (hRaft : bootstrapRaft.spec (GF := GF) (hG := hG))
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG))
    (hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUint : zap.Uint.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG))
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hB : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (hExN : bootstrapBackend.existNamed.law (GF := GF) (hG := hG))
    (hW : bootLeft.haveWALD.law (GF := GF) (hG := hG)) :
    bootstrap.specDist (GF := GF) (hG := hG) :=
  bootstrap.wp_proof_distG4 hClus hStor hFin hRaft hClose hMemberDir hWALDir hPDT hNRT hBytes hWarn hErr hInfo hUint
    hStr hInt hWrap hT hE hUn hDis hRm hB hExH hSnap hC (bootLeft.dbInit_law_holds hB hExN) hW

end proof

end EtcdGrove
end Perennial

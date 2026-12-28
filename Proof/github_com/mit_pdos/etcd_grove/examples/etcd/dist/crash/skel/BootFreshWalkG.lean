/- Lean-first (no Rocq counterpart).

**`bootstrap`'s first start over the skeleton's unborn stores** (M1 row G1; etcd-grove-d4 hSC, 2026-12-11). The port of
`bootstrap.wp_firstG` (`robust/BootFirstG.lean`) and `bootFirstS_holds` (`crash/robust/BootFirstComp.lean`) onto the
skeleton's store specs (`skel/Specs/BootOps.lean`, taken as hypotheses: rows C2-C5, D2-D4) and the member-level triples
(`skel/BootFreshWalk.lean`), with no lent mode, slot, keep or overlay. The walk (`bootstrap.go:52-158`, fork
`ffcd2bf6`):
* `TouchDirAll(cfg.DataDir)`, `TouchDirAll(cfg.MemberDir())`, `bootstrapSnapshot`, `NewRoundTripper`: no abstract change;
* `wal.Exist`: `false`, or `true` (a named blank WAL: `Unsaved` answers `(true, nil)`, `removeBackendDurably` moves
  the data to `d.removed`, `Discard` moves the WAL to `none`; I-F through the member invariant), so `haveWAL` is false
  on both paths and the `haveWAL` branches never run;
* `bootstrapBackend(cfg, false)`: `openStep`, the open backend `backendU`;
* `bootstrapCluster`, `bootstrapStorage` (`wal.Create` at the member: arm `R`, the WAL's handle, `walAbsU ½ (made md
  [] 0)`, receipt 0; `BootFreshStorage.lean`), `Finalize` (on the data store), `bootstrapRaft`.
The walk ends at `bootstrap`'s return in the fresh cell's pre-handover arm (the lead's F3: the handover is at
`EtcdServer.Start`); a crash between `Create`'s commit and the handover is `FreshSpecs.crashR`'s.

The post is G2's `bootstrap.specFresh` (`skel/Specs/NewServerFresh.lean`, `d4-m1-newserver`): the records, the rows
`bootRaftRows`/`bootClusterRows` (`skel/Specs/BootFreshRows.lean`) at the names `bootstrap` computes, `Finalize`'s
tie of the cluster to the backend with the data store's part `finU` (`dataU.Finalize.spec`), the stores' handles, the
WAL's half and receipt 0, the thread token; on an error, the thread token. The error exits (batch 3): the two
`TouchDirAll`s, `Discard` (both arms), `NewRoundTripper`, `bootstrapBackend` (data D3), `bootstrapCluster`, `Finalize`; `wal.Create` has none
(`bootstrapNewWAL` panics on its error, `bootstrap.go:717-720`, so the skeleton keeps `walU.Create` success-only). The link `Lk.B ∗ ∀ γB, Ir γB` goes to the
open (`dataU.bootstrapBackend.spec` takes it, d4-skel `0161d45ffb`).

Defs tier: lemmas over the callees' specs, taken as hypotheses. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterNoMap
public import Proof.errors.OsErr
public import Spec.fmt.ErrorfErr
public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshStorage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section walk
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The Go callees of the fresh walk that move no store** (`bootFirstG.callees` but the stores' operations). -/
structure walkF.callees : Prop where
  hClus : bootstrapCluster.spec (GF := GF) (hG := hG)
  hRaft : bootstrapRaft.spec (GF := GF) (hG := hG)
  hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG)
  hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG)
  hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG)
  hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG)
  hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)
  hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)
  hErr : zap.Error.spec (GF := GF) (hG := hG)
  hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)
  hUint : zap.Uint.spec (GF := GF) (hG := hG)
  hStr : zap.String.spec (GF := GF) (hG := hG)
  hInt : zap.Int'.spec (GF := GF) (hG := hG)
  hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)
  hMeta : marshalWALMetadata.spec (GF := GF) (hG := hG)
  hID : membership.RaftCluster.ID.specFrac (GF := GF) (hG := hG)

/-- `walkF.callees` with predicates of the errors: `E` of those the walk wraps, `Er` of those it returns (p2-su-err), and
(p2-mainlibs, 2026-12-28) a premise `T` of the peer `TLSInfo` that `NewRoundTripper` takes. -/
structure walkF.calleesErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (E Er : GoInterface → IProp GF) : Prop where
  hClus : bootstrapCluster.specFreshErr Er (GF := GF) (hG := hG)
  hRaft : bootstrapRaft.spec (GF := GF) (hG := hG)
  hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG)
  hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG)
  hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG)
  hNRT : rafthttp.NewRoundTripper.specErrT T Er (GF := GF) (hG := hG)
  hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)
  hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)
  hErr : zap.Error.spec (GF := GF) (hG := hG)
  hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)
  hUint : zap.Uint.spec (GF := GF) (hG := hG)
  hStr : zap.String.spec (GF := GF) (hG := hG)
  hInt : zap.Int'.spec (GF := GF) (hG := hG)
  hWrap : fmt.ErrorfWrap.specErr E Er (GF := GF) (hG := hG)
  hMeta : marshalWALMetadata.spec (GF := GF) (hG := hG)
  hID : membership.RaftCluster.ID.specFrac (GF := GF) (hG := hG)

theorem walkF.callees.toErr (h : walkF.callees (GF := GF) (hG := hG)) :
    walkF.calleesErr (fun _ => True) fmtErrorOk errNe (GF := GF) (hG := hG) where
  hClus := bootstrapCluster.spec_fresh h.hClus
  hRaft := h.hRaft
  hMemberDir := h.hMemberDir
  hWALDir := h.hWALDir
  hPDT := h.hPDT
  hNRT := fun tls dt htls _ => h.hNRT tls dt htls
  hBytes := h.hBytes
  hWarn := h.hWarn
  hErr := h.hErr
  hInfo := h.hInfo
  hUint := h.hUint
  hStr := h.hStr
  hInt := h.hInt
  hWrap := fmt.ErrorfWrap.specErr_errNe h.hWrap
  hMeta := h.hMeta
  hID := h.hID


/-- **The first start's walk, over what `bootstrapCluster(cfg, nil, prt)` does** (`hClusM`): `Pm` is what its success says of
the initial cluster, `Rc` what it takes. With the initial cluster in the configuration `Pm` is `True`
(`wp_proofFreshWalkErr`); without it (a nil map) `bootstrapCluster` only fails and `Pm` is `False` (`wp_proofFreshWalkNoMapErr`). -/
theorem bootstrap.wp_proofFreshWalkGen (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (E Er : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] [hA : ErrAny Er] [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hC : walkF.calleesErr T E Er (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    -- the member: K1's view, raft's mark, the names
    (K : SkelK GF) (RH RU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA)
    -- the unborn stores (rows C1-C5, D1-D4) and their laws through the member invariant (rows A4-A7, D5)
    (W : WalUI GF) (D : DataUI GF)
    (hEx : walU.Exist.spec W cfg) (hUn : walU.Unsaved.spec W cfg) (hDis : walU.Discard.specErr E W cfg)
    (hCr : walU.Create.spec W cfg)
    (hBH : walU.backendHard.specErr Er W D cfg) (hDWH : walU.dirWHard.specErr E W cfg) (hOH : walU.openHard.spec W cfg)
    (hRm : dataU.removeBackendDurably.spec D cfg) (hBB : dataU.bootstrapBackend.specErr Er D cfg)
    (hSn : dataU.bootstrapSnapshot.spec D cfg)
    (hTD : dataU.touchData.specErr E D cfg) (hTM : dataU.touchMember.specErr E D cfg)
    (hFin : dataU.Finalize.specErr Er D cfg)
    (hClose : dataU.backendClose.spec D) (hSnL : dataU.snapIs.law D cfg)
    (hem : IF_removed.law K) (hdi : IF_discard.law K) (hop : IF_open.law K) (hpi : IF_preImage.law K)
    (hwn : walU.isNone.law W (D.M \ ↑memberUN)) (hcert : bootCert.law D)
    (hmk : IF_createMOk.law K) (hMW : (↑memberUN : CoPset) ⊆ W.M) (hMD : (↑memberUN : CoPset) ⊆ D.M) (hDcl : D.cl = γ.cl)
    -- `bootstrapCluster` with no WAL, and what its success says
    (Pm : Prop) (Rc : IProp GF) [Persistent Rc]
    (hPm : Pm → bootCfgFresh cfg U ∧ bootGo.idRaftOk cfg U ∧ bootGo.urlsNe U ∧
      bootGo.initMapOk U cfg.InitialClusterToken' ∧ γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧
      ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
        (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (hClusM : ∀ prt : GoInterface,
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Rc ∗
        transport.peerRtOk prt }}
      (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #(null : Loc))) (Val #prt))
    {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
        Er err ∨ ⌜err = GoInterface.nil⌝ ∗ ⌜Pm⌝ ∗ bootCfgRO cfg U ∗
        ∃ bc : bootstrappedCluster, c ↦ bc ∗
          ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
          clusterBuilt bc.cl' U cfg }})
    (Hfits0 : Fs.DirFits cfg.DataDir')
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (HT : T cfg.PeerTLSInfo') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
        ⌜bootCfgOk cfg ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ Rc ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗
        (∀ γB : backend.BNames, Ir γB) ∗ W.walProbeU γw ∗ D.isDataStoreU γd ∗ memberInvU K RH (W.walHandedU γw) RU (D.preFinU γd) cl id γw γd γc γt γa ∗
        bootPreU γd γc d0 }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (Er err ∨ ⌜err = GoInterface.nil ∧ Pm⌝ ∗
          ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
            (bv : bootstrappedRaft) (bkl h ss be : Loc),
          b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
          ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss ∧ bootGo.membersOk cfg U⌝ ∗ transport.peerRtOk bs.prt' ∗
          bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOnU bc.cl' be (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ∗ D.finU γd bkl be Lk Ir cfg ∗
          D.isDataStoreO γd ∗ D.backendU γd bkl Lk γr k0 Ir cfg true ∗ D.snapU γd ss ∗
          snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
          W.walHandleU γw h ∗
          walAbsU γw (1 : Qp).half
            (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
          snapAvailR γa 0) }} := by
  have hRaft := bootstrapRaft.spec_fresh hC.hRaft
  haveI := D.preFinU_timeless γd
  wp_start as ⟨Htt, %Hpure, #Hzlg, #Hfg, %Hev, #HRc, Hrauth, #Htp, #Hol, HLB, HIr, Hws, Hds, #Hmi, Hb⟩
  obtain ⟨Hcok, Hwb, Hdb, HsnOk⟩ := Hpure
  have Hnf : cfg.UnsafeNoFsync' = false := Hcok.2.2.2.2.2.2.1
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
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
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
  wp_apply (hTD γd) $$ [Hds] as %terr Ht
  · iframe Hds; try iframe #
  icases Ht with (⟨%Heq, Hds⟩ | ⟨%Hne, #Hte⟩)
  rotate_right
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
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (by decide) (by decide))
      $$ [$Hasl $Hte] as %e0 He0
    iapply HΦ; iframe Htt
    ileft; iexact He0
  subst Heq
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := by have := Hfits0.1; omega
  wp_auto
  -- `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (hTM γd) $$ [Hds] as %terr Ht
  · iframe Hds; try iframe #
  icases Ht with (⟨%Heq, Hds⟩ | ⟨%Hne, #Hte⟩)
  rotate_right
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
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (by decide) (by decide))
      $$ [$Hasl $Hte] as %e0 He0
    iapply HΦ; iframe Htt
    ileft; iexact He0
  subst Heq
  wp_auto
  -- `bootstrapSnapshot(cfg)`
  wp_apply (hSn γd) $$ [Hds] as %ss ⟨Hds, Hsnap⟩
  · iframe Hds; try iframe #
  icases hSnL γd ss $$ Hsnap with ⟨#Hss, Hsnap⟩
  -- `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1 HT) as %prt %perr Hprt
  icases Hprt with (He0 | ⟨%Heq, #HprtOk⟩)
  · ihave %Hne := hA.ne _ $$ He0
    obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htt; ileft; iexact He0
  subst Heq
  wp_auto
  -- `wal.Exist(cfg.WALDir())`
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply (hEx γw) $$ [Hws] as %hb Hex
  · iframe Hws; try iframe #
  try wp_auto
  -- `if haveWAL { … }`: on a named blank WAL, `Unsaved` → `(true, nil)`, `removeBackendDurably`, `Discard`,
  -- `haveWAL = false`; both paths join at `haveWAL` false, the data at some state, or at `Discard`'s error (`bootstrap`
  -- returns it wrapped)
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ ∃ d1 : DA, haveWAL_ptr ↦ false ∗ W.isWalStoreU γw ∗ D.isDataStoreUS γd ∗
        D.snapU γd ss ∗ bootPreU γd γc d1 ∗ (∃ b0 : Loc, b_ptr ↦ b0) ∗ ∃ e0 : GoInterface, err_ptr ↦ e0) ∨
      (⌜v = returnVal #()⌝ ∗ ∃ e : GoInterface, Er e ∗ b_ptr ↦ (null : Loc) ∗ err_ptr ↦ e) ∨
      -- a torn first `Save` (ledger 2026-12-11): `Unsaved` not `(true, nil)`, Go keeps the WAL, `haveWAL` stays true
      (⌜v = executeVal⌝ ∗ haveWAL_ptr ↦ true ∗ W.walHardU γw ∗ D.isDataStoreUS γd ∗
        D.snapU γd ss ∗ bootPreU γd γc d0 ∗ (∃ b0 : Loc, b_ptr ↦ b0) ∗ ∃ e0 : GoInterface, err_ptr ↦ e0)))
    with [haveWAL Hds Hb Hex Hsnap b err]
  · icases Hex with (⟨%Hb0, Hws⟩ | ⟨%Hb1, Hseen⟩)
    · ileft
      isplitr
      · ipureintro; trivial
      iexists d0
      iframe
    · exact absurd Hb1 (by simp_all)
  · icases Hex with (⟨%Hb0, -⟩ | ⟨%Hb1, Hseen⟩)
    · exact absurd Hb0 (by simp_all)
    try subst Hb1
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
    · iframe DedicatedWALDirF
    wp_apply (hUn γw) $$ [Hseen] as %ub %uerr Hu
    · iframe Hseen; try iframe #
    icases Hu with (⟨%Hu, Hseen⟩ | ⟨%Hu, Hhard⟩)
    rotate_left
    · -- a torn first `Save` (ledger 2026-12-11): `(false, nil)` or an error; Go keeps the WAL (`bootstrap.go:89-101`)
      cases uerr with
      | nil =>
        obtain rfl : ub = false := by
          cases ub
          · rfl
          · exact absurd ⟨rfl, rfl⟩ Hu
        wp_auto
        iright; iright
        isplitr
        · ipureintro; rfl
        iframe
      | ok ue =>
        wp_auto
        wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWDw
        · iframe DedicatedWALDirF
        wp_apply hC.hStr as %f1 -
        wp_apply hC.hErr as %f2 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl -
        wp_auto
        wp_apply hC.hWarn
        · iexact Hzlg
        try wp_auto
        iright; iright
        isplitr
        · ipureintro; rfl
        iframe
    obtain ⟨rfl, rfl⟩ := Hu
    wp_auto
    wp_apply (removeBackendDurably_member (K := K) (RH := RH) (WH := W.walHandedU γw) (RU := RU) (FU := D.preFinU γd) (cl := cl) (id := id)
        (γw := γw) (γd := γd) (γc := γc) (γt := γt) (γa := γa) D cfg hRm hem hMD d0 ss) $$ [Hds Hsnap Hb]
      as %rerr ⟨%Hre, Hds, Hsnap, Hb⟩
    · iframe Hds Hsnap Hb; try iframe #
    subst Hre
    wp_auto
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
    · iframe DedicatedWALDirF
    wp_apply (walDiscard_memberErr (E := E) (K := K) (RH := RH) (WH := W.walHandedU γw) (RU := RU) (FU := D.preFinU γd) (cl := cl) (id := id)
        (γw := γw) (γd := γd) (γc := γc) (γt := γt) (γa := γa) W cfg hDis hdi hMW d0.removed
        ⟨rfl, rfl⟩) $$ [Hseen Hb]
      as %derr Hd
    · iframe Hseen Hb; try iframe #
    icases Hd with (⟨%Hde, Hws, Hb⟩ | ⟨%Hne, #Hde⟩ | ⟨%Hne, #Hde, -⟩)
    rotate_left
    · -- `RemoveAll` failed: `bootstrap` returns the wrapped error (`fmt.Errorf("cannot discard the unsaved WAL: %w")`)
      obtain ⟨di, rfl⟩ : ∃ di, derr = GoInterface.ok di := by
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
      wp_apply (hC.hWrap go!"cannot discard the unsaved WAL: " _ di (by decide) (by decide))
        $$ [$Hasl $Hde] as %e0 He0
      try wp_auto
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
    · -- `syncDir` failed after the rename: the same return
      obtain ⟨di, rfl⟩ : ∃ di, derr = GoInterface.ok di := by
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
      wp_apply (hC.hWrap go!"cannot discard the unsaved WAL: " _ di (by decide) (by decide))
        $$ [$Hasl $Hde] as %e0 He0
      try wp_auto
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
    subst Hde
    wp_auto
    ileft
    isplitr
    · ipureintro; rfl
    iexists d0.removed
    iframe
  iintro HQ
  icases HQ with (⟨%Hv, %d1, haveWAL, Hws, Hds, Hsnap, Hb, ⟨%b0, b⟩, %e0, err⟩ | ⟨%Hv, %e, He, b, err⟩ |
    ⟨%Hv, haveWAL, Hhard, Hds, Hsnap, Hb, ⟨%b0, b⟩, %e0, err⟩)
  rotate_left
  · subst Hv
    wp_auto
    iapply HΦ; iframe Htt; ileft; iexact He
  · -- the `haveWAL` path at a torn first `Save`: an error, or `Fatal` (`walU.openHard.spec`)
    subst Hv
    wp_pure_lc Hl1
    wp_pure_lc Hl2
    wp_pure_lc Hl3
    wp_auto
    ihave Hlc3 : £ 3 $$ [Hl1 Hl2 Hl3]
    · iapply (lc_split (n := 2) (m := 1)).2; iframe Hl3
      iapply (lc_split (n := 1) (m := 1)).2; iframe
    ihave ⟨Hds, Hcert⟩ := (hcert γd) $$ Hds
    ihave Hau := memberU_dataUpd K RH (W.walHandedU γw) RU (D.preFinU γd) cl id γw γd γc γt γa d0 openStep hop D.M hMD
      $$ Hmi Hb
    wp_apply (hBH γw γd ss (fun _ _ => bootPreU (GF := GF) γd γc (openStep d0)) Lk γr k0 Ir)
      $$ [Hlc3 Hhard Hds Hsnap Hcert Hau HLB HIr] as %bkl %berr Hbk
    · rw [hDcl]
      iframe Hlc3 Hhard Hds Hsnap Hcert Hau HLB HIr Hfg Htp Hol; try iframe #
      ipureintro; exact ⟨⟨Hcok, Hlen, Hwd, Hdb, HsnOk⟩, Hev⟩
    icases Hbk with (He0 | ⟨%Heq, HFh1⟩)
    · ihave %Hne := hA.ne _ $$ He0
      obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
        cases berr with
        | nil => exact absurd rfl Hne
        | ok bi => exact ⟨bi, rfl⟩
      wp_auto
      iapply HΦ; iframe Htt; ileft; iexact He0
    subst Heq
    wp_auto
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWDh
    · iframe DedicatedWALDirF
    wp_apply (hDWH γw bkl) $$ [HFh1] as %werr ⟨#Hwe, HFh2⟩
    · iframe HFh1; try iframe #
    cases werr with
    | ok wi =>
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_auto
      ihave #Hwe' := errOrNil_ne E _ (by intro hc; cases hc) $$ Hwe
      rw [show (go!"cannot write to WAL directory: %w" : GoString) =
        go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
      wp_apply (hC.hWrap go!"cannot write to WAL directory: " _ wi (by decide) (by decide))
        $$ [Hasl] as %e0 He0
      · iframe Hasl Hwe'
      iapply HΦ; iframe Htt
      ileft; iexact He0
    | nil =>
      wp_auto
      wp_apply hC.hInfo
      · iexact Hzlg
      wp_apply (hOH Hnf γw bkl) $$ [HFh2] as %bw %e Hf
      · iframe HFh2; try iframe #
      iexfalso; iexact Hf
  subst Hv
  wp_pure_lc Hl1
  wp_pure_lc Hl2
  wp_pure_lc Hl3
  wp_auto
  ihave Hlc3 : £ 3 $$ [Hl1 Hl2 Hl3]
  · iapply (lc_split (n := 2) (m := 1)).2; iframe Hl3
    iapply (lc_split (n := 1) (m := 1)).2; iframe
  -- `bootstrapBackend(cfg, false)`
  wp_apply (bootstrapBackend_memberErr K RH (W.walHandedU γw) RU (D.preFinU γd) cl id γw γd γc γt γa Er D W cfg hBB hop hpi hwn hcert hMD d1
      Lk γr k0 Ir ss) $$ [Hds Hsnap Hb Hws HLB HIr Hlc3] as %bkl %berr Hbb
  · rw [hDcl]
    iframe Hds Hsnap Hb Hws HLB HIr Hfg Htp Hlc3; try iframe #
    ipureintro; exact ⟨Hcok, Hev⟩
  icases Hbb with (⟨%Hbe, Hds, Hsnap, Hbk, Hb, Hws⟩ | He0)
  rotate_left
  · -- the open's error (`Validate` at an existing backend, data D3): `bootstrap` returns it (`bootstrap.go:78-80`)
    ihave %Hne := hA.ne _ $$ He0
    obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htt; ileft; iexact He0
  subst Hbe
  wp_auto
  -- `bootstrapCluster(cfg, nil, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  wp_apply (hClusM prt) as %c %cerr Hc
  · iframe #
  icases Hc with (He0 | ⟨%Heq, %HPm, #Hro, %bc, Hc, %Hbc, Hcb⟩)
  · ihave %Hne := hA.ne _ $$ He0
    obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    wp_apply (hClose γd bkl Lk γr k0 Ir cfg false) $$ [Hds Hbk] as -
    · iframe Hds Hbk; try iframe #
    iapply HΦ; iframe Htt; ileft; iexact He0
  subst Heq
  obtain ⟨Hfresh, Hidr, Hune, HiOk, Hvs, Hlog⟩ := hPm HPm
  wp_auto
  -- `bootstrapStorage(cfg, backend, nil, cluster)`: `wal.Create` at the member (arm `R`)
  wp_apply hC.hInfo
  · iexact Hzlg
  iunfold clusterBuilt at Hcb
  icases Hcb with ⟨%ms, %lgc, %rp, %dp, %Hclnn0, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
    Hrmm, Hdg, Hdgv, Hml, Hvc⟩
  wp_apply (bootstrapStorage.wp_proofFreshU hC.hMeta hC.hID hC.hWALDir K RH RU (D.preFinU γd) cl id γw γd γc γt γa W cfg hCr hmk hMW
      bkl c bc (DFrac.own 1) (DFrac.own 1) (bootGo.cid U cfg.InitialClusterToken') (openStep d1) (openStep_db d1)
      Hnf Hwne) $$ [Hc Hcid Hws Hb]
    as %sl ⟨%sto, %bw, %h, Hs, Hbw, %Hsto, Hh, Hwa, H0, Hfu, Hc, Hcid⟩
  · iframe Hc Hcid Hws Hb; iframe #
  obtain ⟨hstob, hbw⟩ := Hsto
  have hbw' := hbw
  obtain ⟨hbwlg, hhw, hbww, hst, hents, hsnap, hmeta⟩ := hbw'
  -- `cluster.Finalize(cfg, s)`
  wp_apply (hFin U c sl bc sto bw γd bkl Lk γr k0 Ir hstob hhw Hbc.2.2 HiOk Hbc.1)
    $$ [Hc Hs Hbw Hds Hbk Hfu Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc]
    as %ferr ⟨Hc, Hs, Hbw, Hds, -, Hfin⟩
  · iframe Hc Hs Hbw Hds Hbk Hfu; iframe #
    iunfold clusterBuilt
    iexists ms, lgc, rp, dp
    isplitr
    · ipureintro; exact Hclnn0
    iframe Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc Hlgok
  icases Hfin with (⟨He0, Hbk⟩ | ⟨%Heq, Hbk, %be, Hdone, HFP⟩)
  · ihave %Hne := hA.ne _ $$ He0
    obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    wp_apply (hClose γd bkl Lk γr k0 Ir cfg true) $$ [Hds Hbk] as -
    · iframe Hds Hbk; try iframe #
    iapply HΦ; iframe Htt; ileft; iexact He0
  subst Heq
  wp_auto
  -- `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  iunfold bootClusterDone at Hdone
  iNamed Hdone
  icases Hmem with ⟨Hmem, Hvt⟩
  wp_apply (hRaft cfg U c sto.wal' bc bw (DFrac.own 1) (DFrac.own 1) Hfresh.1 Hcok Hbc.2.2 Hidr Hune hhw hst
      hents hsnap) $$ [Hc Hbw Hrauth Hmem] as %rl ⟨%bv, Hr, Hraft, Hc, Hbw, Hmem⟩
  · iframe Hc Hbw Hrauth Hmem; iframe #
  icombine Hmem Hvt as Hmem
  -- the record
  iapply HΦ
  iframe Htt
  iright
  isplitr
  · ipureintro; exact ⟨rfl, HPm⟩
  obtain ⟨bl, hB, hboot⟩ := Hlog
  have hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot := by
    rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hB
  iexists _, sto, bw, bc, bv, bkl, h, ss, be
  rw [← Hbc.1]
  iunfold bootRaftRows
  iunfold bootClusterRows
  iframe
  isplitr
  · ipureintro; exact ⟨hstob, hbw, rfl, Hbc.2.2⟩
  isplitr
  · iexact HprtOk
  isplitr
  · ipureintro; exact ⟨Hvs, hlog⟩
  isplitr
  · iframe Hcl Hrc Hrcd Hcid Hclg Hmembers
    ipureintro; exact ⟨Hclnn, Hbc.1, Hbc.2.1⟩
  iexact Hss

/-- `bootstrap.wp_proofFreshWalk` for any predicates of the errors: `E` of those it wraps, `Er` of those it returns
(p2-su-err). -/
theorem bootstrap.wp_proofFreshWalkErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (E Er : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] [hA : ErrAny Er] [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hC : walkF.calleesErr T E Er (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    -- the member: K1's view, raft's mark, the names
    (K : SkelK GF) (RH RU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA)
    -- the unborn stores (rows C1-C5, D1-D4) and their laws through the member invariant (rows A4-A7, D5)
    (W : WalUI GF) (D : DataUI GF)
    (hEx : walU.Exist.spec W cfg) (hUn : walU.Unsaved.spec W cfg) (hDis : walU.Discard.specErr E W cfg)
    (hCr : walU.Create.spec W cfg)
    (hBH : walU.backendHard.specErr Er W D cfg) (hDWH : walU.dirWHard.specErr E W cfg) (hOH : walU.openHard.spec W cfg)
    (hRm : dataU.removeBackendDurably.spec D cfg) (hBB : dataU.bootstrapBackend.specErr Er D cfg)
    (hSn : dataU.bootstrapSnapshot.spec D cfg)
    (hTD : dataU.touchData.specErr E D cfg) (hTM : dataU.touchMember.specErr E D cfg)
    (hFin : dataU.Finalize.specErr Er D cfg)
    (hClose : dataU.backendClose.spec D) (hSnL : dataU.snapIs.law D cfg)
    (hem : IF_removed.law K) (hdi : IF_discard.law K) (hop : IF_open.law K) (hpi : IF_preImage.law K)
    (hwn : walU.isNone.law W (D.M \ ↑memberUN)) (hcert : bootCert.law D)
    (hmk : IF_createMOk.law K) (hMW : (↑memberUN : CoPset) ⊆ W.M) (hMD : (↑memberUN : CoPset) ⊆ D.M) (hDcl : D.cl = γ.cl)
    -- `bootstrap.spec`'s premises
    (Hidr : bootGo.idRaftOk cfg U) (Hune : bootGo.urlsNe U)
    (HU : bootGo.bootURLsPlain U) (Hfips : crypto.fips140.GodebugFips140Off)
    (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hlog : ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (HT : T cfg.PeerTLSInfo') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
        ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗
        (∀ γB : backend.BNames, Ir γB) ∗ W.walProbeU γw ∗ D.isDataStoreU γd ∗ memberInvU K RH (W.walHandedU γw) RU (D.preFinU γd) cl id γw γd γc γt γa ∗
        bootPreU γd γc d0 }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
            (bv : bootstrappedRaft) (bkl h ss be : Loc),
          b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
          ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss ∧ bootGo.membersOk cfg U⌝ ∗ transport.peerRtOk bs.prt' ∗
          bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOnU bc.cl' be (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ∗ D.finU γd bkl be Lk Ir cfg ∗
          D.isDataStoreO γd ∗ D.backendU γd bkl Lk γr k0 Ir cfg true ∗ D.snapU γd ss ∗
          snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
          W.walHandleU γw h ∗
          walAbsU γw (1 : Qp).half
            (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
          snapAvailR γa 0) }} := by
  iintro %Φ ⟨#Hpkg, Htt, %Hp, #Hzlg, Hfg, Hev, #Hro, Hrauth, Htp, #Hnet, H⟩ HΦ
  obtain ⟨Hcok, Hfresh, HpR⟩ := Hp
  iapply (bootstrap.wp_proofFreshWalkGen T E Er hC cfg U γ N Lk γr k0 Ir K RH RU cl id γw γd γc γt γa d0 W D hEx hUn hDis hCr hBH hDWH hOH hRm hBB hSn hTD
    hTM hFin hClose hSnL hem hdi hop hpi hwn hcert hmk hMW hMD hDcl
    True iprop(bootCfgRO cfg U ∗ ∃ H : http.HttpNet GF, bootNetOk H cfg U)
    (fun _ => ⟨Hfresh, Hidr, Hune, HiOk, Hvs, Hlog⟩) ?_ Hfresh.2.2.2 Hwd HT) $$ [Htt Hfg Hev Hrauth Htp H]
  · intro prt
    iintro %Φ' ⟨#Hp, #Hz, ⟨#Hr, ⟨%Hn, #Hn⟩⟩, #Ht⟩ HΦ'
    iapply (hC.hClus cfg U Hn prt Hfresh HU Hfips HiOk) $$ []
    · iframe #
    iintro !> %c %err Hres
    iapply HΦ'
    icases Hres with (He | ⟨%h, Hres⟩)
    · ileft; iexact He
    iright
    iframe Hr Hres
    ipureintro; exact h
  · iframe Hpkg Htt Hzlg Hfg Hev Hrauth Htp Hro Hnet H
    ipureintro; exact ⟨Hcok, HpR⟩
  iintro !> %b %err ⟨Htt, Hres⟩
  iapply HΦ
  iframe Htt
  icases Hres with (He | ⟨%h, Hres⟩)
  · ileft; iexact He
  iright
  iframe Hres
  ipureintro; exact h.1

/-- **The walk with no initial cluster** (a nil map, `embed.StartEtcd`'s for an initialized member): `bootstrap` fails, with an
error `Er` holds of (or ends the process at a torn WAL). -/
theorem bootstrap.wp_proofFreshWalkNoMapErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (E Er : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] [hA : ErrAny Er] [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hC : walkF.calleesErr T E Er (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    -- the member: K1's view, raft's mark, the names
    (K : SkelK GF) (RH RU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA)
    -- the unborn stores (rows C1-C5, D1-D4) and their laws through the member invariant (rows A4-A7, D5)
    (W : WalUI GF) (D : DataUI GF)
    (hEx : walU.Exist.spec W cfg) (hUn : walU.Unsaved.spec W cfg) (hDis : walU.Discard.specErr E W cfg)
    (hCr : walU.Create.spec W cfg)
    (hBH : walU.backendHard.specErr Er W D cfg) (hDWH : walU.dirWHard.specErr E W cfg) (hOH : walU.openHard.spec W cfg)
    (hRm : dataU.removeBackendDurably.spec D cfg) (hBB : dataU.bootstrapBackend.specErr Er D cfg)
    (hSn : dataU.bootstrapSnapshot.spec D cfg)
    (hTD : dataU.touchData.specErr E D cfg) (hTM : dataU.touchMember.specErr E D cfg)
    (hFin : dataU.Finalize.specErr Er D cfg)
    (hClose : dataU.backendClose.spec D) (hSnL : dataU.snapIs.law D cfg)
    (hem : IF_removed.law K) (hdi : IF_discard.law K) (hop : IF_open.law K) (hpi : IF_preImage.law K)
    (hwn : walU.isNone.law W (D.M \ ↑memberUN)) (hcert : bootCert.law D)
    (hmk : IF_createMOk.law K) (hMW : (↑memberUN : CoPset) ⊆ W.M) (hMD : (↑memberUN : CoPset) ⊆ D.M) (hDcl : D.cl = γ.cl)
    (hClusN : bootstrapCluster.specNoMapErr Er (GF := GF) (hG := hG))
    (Hnew : cfg.NewCluster' = true) (Hmap : cfg.InitialPeerURLsMap' = null) (Hfits0 : Fs.DirFits cfg.DataDir')
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (HT : T cfg.PeerTLSInfo') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
        ⌜bootCfgOk cfg ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗
        (∀ γB : backend.BNames, Ir γB) ∗ W.walProbeU γw ∗ D.isDataStoreU γd ∗ memberInvU K RH (W.walHandedU γw) RU (D.preFinU γd) cl id γw γd γc γt γa ∗
        bootPreU γd γc d0 }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗ Er err }} := by
  iintro %Φ ⟨#Hpkg, Htt, %Hp, #Hzlg, Hfg, Hev, Hrauth, Htp, H⟩ HΦ
  iapply (bootstrap.wp_proofFreshWalkGen T E Er hC cfg ⟨[], [], ∅, fun _ => []⟩ γ N Lk γr k0 Ir K RH RU cl id γw γd γc γt γa d0 W D hEx hUn hDis hCr hBH hDWH hOH hRm hBB hSn hTD
    hTM hFin hClose hSnL hem hdi hop hpi hwn hcert hmk hMW hMD hDcl
    False iprop(True) (fun h => h.elim) ?_ Hfits0 Hwd HT) $$ [Htt Hfg Hev Hrauth Htp H]
  · intro prt
    iintro %Φ' ⟨#Hp, -, -, -⟩ HΦ'
    iapply (hClusN cfg prt Hnew Hmap) $$ Hp
    iintro !> %c %err He
    iapply HΦ'
    ileft; iexact He
  · iframe Hpkg Htt Hzlg Hfg Hev Hrauth Htp H
    ipureintro; exact Hp
  iintro !> %b %err ⟨Htt, Hres⟩
  iapply HΦ
  iframe Htt
  icases Hres with (He | ⟨%h, -⟩)
  · iexact He
  exact h.2.elim

/-- **`bootstrap`'s first start over the unborn stores** (row G1; see the file header). -/
theorem bootstrap.wp_proofFreshWalk [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hC : walkF.callees (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    -- the member: K1's view, raft's mark, the names
    (K : SkelK GF) (RH RU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA)
    -- the unborn stores (rows C1-C5, D1-D4) and their laws through the member invariant (rows A4-A7, D5)
    (W : WalUI GF) (D : DataUI GF)
    (hEx : walU.Exist.spec W cfg) (hUn : walU.Unsaved.spec W cfg) (hDis : walU.Discard.spec W cfg)
    (hCr : walU.Create.spec W cfg)
    (hBH : walU.backendHard.spec W D cfg) (hDWH : walU.dirWHard.spec W cfg) (hOH : walU.openHard.spec W cfg)
    (hRm : dataU.removeBackendDurably.spec D cfg) (hBB : dataU.bootstrapBackend.spec D cfg)
    (hSn : dataU.bootstrapSnapshot.spec D cfg)
    (hTD : dataU.touchData.spec D cfg) (hTM : dataU.touchMember.spec D cfg)
    (hFin : dataU.Finalize.spec D cfg)
    (hClose : dataU.backendClose.spec D) (hSnL : dataU.snapIs.law D cfg)
    (hem : IF_removed.law K) (hdi : IF_discard.law K) (hop : IF_open.law K) (hpi : IF_preImage.law K)
    (hwn : walU.isNone.law W (D.M \ ↑memberUN)) (hcert : bootCert.law D)
    (hmk : IF_createMOk.law K) (hMW : (↑memberUN : CoPset) ⊆ W.M) (hMD : (↑memberUN : CoPset) ⊆ D.M) (hDcl : D.cl = γ.cl)
    -- `bootstrap.spec`'s premises
    (Hidr : bootGo.idRaftOk cfg U) (Hune : bootGo.urlsNe U)
    (HU : bootGo.bootURLsPlain U) (Hfips : crypto.fips140.GodebugFips140Off)
    (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hlog : ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
        ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗
        (∀ γB : backend.BNames, Ir γB) ∗ W.walProbeU γw ∗ D.isDataStoreU γd ∗ memberInvU K RH (W.walHandedU γw) RU (D.preFinU γd) cl id γw γd γc γt γa ∗
        bootPreU γd γc d0 }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
            (bv : bootstrappedRaft) (bkl h ss be : Loc),
          b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
          ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss ∧ bootGo.membersOk cfg U⌝ ∗ transport.peerRtOk bs.prt' ∗
          bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOnU bc.cl' be (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ∗ D.finU γd bkl be Lk Ir cfg ∗
          D.isDataStoreO γd ∗ D.backendU γd bkl Lk γr k0 Ir cfg true ∗ D.snapU γd ss ∗
          snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
          W.walHandleU γw h ∗
          walAbsU γw (1 : Qp).half
            (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
          snapAvailR γa 0) }} :=
  bootstrap.wp_proofFreshWalkErr (fun _ => True) fmtErrorOk errNe hC.toErr cfg U γ N Lk γr k0 Ir K RH RU cl id γw γd γc γt γa d0 W D hEx hUn hDis hCr hBH hDWH hOH hRm hBB hSn hTD hTM hFin hClose hSnL hem hdi hop hpi hwn hcert hmk hMW hMD hDcl Hidr Hune HU Hfips HiOk Hvs Hlog Hwd trivial

end walk

section real
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What the fresh walk takes of the realization `R` in generation `L`** (rows C2-C5, D2-D5, A4-A7, F4; each a
hypothesis another helper proves): the unborn stores' specs (`BootOps`) at `R.FW L`, `R.FD L`, the member laws, the
masks, the store's mark (`FreshSpecs.whEq`), `Finalize` on the data store (`finU`), and the Go callees that
move no store, at every configuration and registry name. -/
structure walkF.hyps (R : ImgR GF) (L : GooseLocalGS GF) : Prop where
  callees : ∀ reg : GName,
    letI : MemStorReg GF := ⟨reg⟩; walkF.callees (GF := GF) (hG := ⟨G, atCtx L⟩)
  ex : ∀ cfg, R.cfgOk cfg → walU.Exist.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  un : ∀ cfg, R.cfgOk cfg → walU.Unsaved.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  dis : ∀ cfg, R.cfgOk cfg → walU.Discard.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  cr : ∀ cfg, R.cfgOk cfg → walU.Create.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  /-- the `haveWAL` path at a torn first `Save` (ledger 2026-12-11) -/
  bh : ∀ cfg, R.cfgOk cfg → walU.backendHard.spec (hG := ⟨G, atCtx L⟩) (R.FW L) (R.FD L) cfg
  dwh : ∀ cfg, R.cfgOk cfg → walU.dirWHard.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  oh : ∀ cfg, R.cfgOk cfg → walU.openHard.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  rm : ∀ cfg, R.cfgOk cfg → dataU.removeBackendDurably.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  bb : ∀ cfg, R.cfgOk cfg → dataU.bootstrapBackend.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  sn : ∀ cfg, R.cfgOk cfg → dataU.bootstrapSnapshot.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  td : ∀ cfg, R.cfgOk cfg → dataU.touchData.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  tm : ∀ cfg, R.cfgOk cfg → dataU.touchMember.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  fin : ∀ cfg, R.cfgOk cfg → dataU.Finalize.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  close : dataU.backendClose.spec (hG := ⟨G, atCtx L⟩) (R.FD L)
  snapIs : ∀ cfg, R.cfgOk cfg → dataU.snapIs.law (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  em : IF_removed.law R.K
  di : IF_discard.law R.K
  op : IF_open.law R.K
  /-- I-F, D3-13: arm `U` at no WAL gives `bootstrapBackend`'s pre-`Create` fact (K1 through the maps). -/
  pi : IF_preImage.law R.K
  /-- I-F, D3-13: the WAL store's examined handle is at no WAL (the WAL store's realization), at the data update's
  mask inside the member invariant. -/
  wn : walU.isNone.law (hG := ⟨G, atCtx L⟩) (R.FW L) ((R.FD L).M \ ↑memberUN)
  cert : bootCert.law (R.FD L)
  cmk : IF_createMOk.law R.K
  mW : (↑memberUN : CoPset) ⊆ (R.FW L).M
  mD : (↑memberUN : CoPset) ⊆ (R.FD L).M
  wh : ∀ γw, (R.FW L).walHandedU γw = R.WH L γw

/-- `walkF.hyps` with predicates of the errors: `E` of those the walk wraps, `Er` of those it returns (p2-su-err). -/
structure walkF.hypsErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (E Er : GoInterface → IProp GF) (R : ImgR GF) (L : GooseLocalGS GF) : Prop where
  callees : ∀ reg : GName,
    letI : MemStorReg GF := ⟨reg⟩; walkF.calleesErr T E Er (GF := GF) (hG := ⟨G, atCtx L⟩)
  ex : ∀ cfg, R.cfgOk cfg → walU.Exist.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  un : ∀ cfg, R.cfgOk cfg → walU.Unsaved.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  dis : ∀ cfg, R.cfgOk cfg → walU.Discard.specErr E (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  cr : ∀ cfg, R.cfgOk cfg → walU.Create.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  /-- the `haveWAL` path at a torn first `Save` (ledger 2026-12-11) -/
  bh : ∀ cfg, R.cfgOk cfg → walU.backendHard.specErr Er (hG := ⟨G, atCtx L⟩) (R.FW L) (R.FD L) cfg
  dwh : ∀ cfg, R.cfgOk cfg → walU.dirWHard.specErr E (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  oh : ∀ cfg, R.cfgOk cfg → walU.openHard.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg
  rm : ∀ cfg, R.cfgOk cfg → dataU.removeBackendDurably.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  bb : ∀ cfg, R.cfgOk cfg → dataU.bootstrapBackend.specErr Er (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  sn : ∀ cfg, R.cfgOk cfg → dataU.bootstrapSnapshot.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  td : ∀ cfg, R.cfgOk cfg → dataU.touchData.specErr E (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  tm : ∀ cfg, R.cfgOk cfg → dataU.touchMember.specErr E (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  fin : ∀ cfg, R.cfgOk cfg → dataU.Finalize.specErr Er (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  close : dataU.backendClose.spec (hG := ⟨G, atCtx L⟩) (R.FD L)
  snapIs : ∀ cfg, R.cfgOk cfg → dataU.snapIs.law (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  em : IF_removed.law R.K
  di : IF_discard.law R.K
  op : IF_open.law R.K
  /-- I-F, D3-13: arm `U` at no WAL gives `bootstrapBackend`'s pre-`Create` fact (K1 through the maps). -/
  pi : IF_preImage.law R.K
  /-- I-F, D3-13: the WAL store's examined handle is at no WAL (the WAL store's realization), at the data update's
  mask inside the member invariant. -/
  wn : walU.isNone.law (hG := ⟨G, atCtx L⟩) (R.FW L) ((R.FD L).M \ ↑memberUN)
  cert : bootCert.law (R.FD L)
  cmk : IF_createMOk.law R.K
  mW : (↑memberUN : CoPset) ⊆ (R.FW L).M
  mD : (↑memberUN : CoPset) ⊆ (R.FD L).M
  wh : ∀ γw, (R.FW L).walHandedU γw = R.WH L γw

/-- **G2's `bootstrap.specFresh` from the walk** (row G1 at the realization): `bootstrap.wp_proofFreshWalk` at `R`'s
families, raft's mark `RHf`, the store's mark `R.WH` (`whEq`). -/
theorem bootstrap.specFresh_holds (R : ImgR GF) (L : GooseLocalGS GF)
    (h : walkF.hyps R L) : bootstrap.specFresh R L := by
  intro _ _ cfg U γ N Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hcl hok
  obtain ⟨Hidr, Hune, HU, Hfips, HiOk, Hvs, Hlog, Hwd⟩ := hok
  have hw := h.wh γw
  rw [← hw]
  letI : MemStorReg GF := ⟨γ.reg⟩
  exact bootstrap.wp_proofFreshWalk (hG := ⟨G, atCtx L⟩) (h.callees γ.reg) cfg U γ N Lk γr k0 Ir R.K (RHf R L γw γp γs) (R.U L γw) R.cl R.id
    γw γd γc γt γa d0 (R.FW L) (R.FD L) (h.ex cfg hcfg) (h.un cfg hcfg) (h.dis cfg hcfg) (h.cr cfg hcfg)
    (h.bh cfg hcfg) (h.dwh cfg hcfg) (h.oh cfg hcfg) (h.rm cfg hcfg)
    (h.bb cfg hcfg) (h.sn cfg hcfg) (h.td cfg hcfg) (h.tm cfg hcfg) (h.fin cfg hcfg) h.close (h.snapIs cfg hcfg) h.em h.di h.op h.pi h.wn h.cert h.cmk h.mW h.mD hcl
    Hidr Hune HU Hfips HiOk Hvs Hlog Hwd

/-- `bootstrap.specFresh_holds` for any predicates of the errors (p2-su-err). -/
theorem bootstrap.specFreshErr_holds (R : ImgR GF) (L : GooseLocalGS GF) (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop)
    (E Er : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] (hA : ErrAny (hG := ⟨G, atCtx L⟩) Er)
    (h : walkF.hypsErr T E Er R L) : bootstrap.specFreshErr T Er R L := by
  intro _ _ cfg U γ N Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hcl hok HT
  obtain ⟨Hidr, Hune, HU, Hfips, HiOk, Hvs, Hlog, Hwd⟩ := hok
  have hw := h.wh γw
  rw [← hw]
  letI : MemStorReg GF := ⟨γ.reg⟩
  exact bootstrap.wp_proofFreshWalkErr (hG := ⟨G, atCtx L⟩) T E Er (hA := hA) (h.callees γ.reg) cfg U γ N Lk γr k0 Ir R.K (RHf R L γw γp γs) (R.U L γw) R.cl R.id
    γw γd γc γt γa d0 (R.FW L) (R.FD L) (h.ex cfg hcfg) (h.un cfg hcfg) (h.dis cfg hcfg) (h.cr cfg hcfg)
    (h.bh cfg hcfg) (h.dwh cfg hcfg) (h.oh cfg hcfg) (h.rm cfg hcfg)
    (h.bb cfg hcfg) (h.sn cfg hcfg) (h.td cfg hcfg) (h.tm cfg hcfg) (h.fin cfg hcfg) h.close (h.snapIs cfg hcfg) h.em h.di h.op h.pi h.wn h.cert h.cmk h.mW h.mD hcl
    Hidr Hune HU Hfips HiOk Hvs Hlog Hwd HT

end real

end Skel
end etcd_dist
end EtcdGrove
end Perennial

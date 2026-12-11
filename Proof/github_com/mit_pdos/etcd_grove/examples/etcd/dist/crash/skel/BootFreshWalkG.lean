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
tie of the cluster to the backend, the stores' handles, the WAL's half and receipt 0, the link `Lk.B ∗ ∀ γB, Ir γB`
untouched (the lead's choice (c) (i): `dataU.serverRows.law` consumes it), the thread token; on an error, the thread
token.

**PENDING (d4-skel-fix, the lead's F2/F4).** Four specs are local abbrevs here (`walkP.*`) until the FIX helper's
texts land in `BootOps`: `Finalize` and the backend's `Close` over `backendU`, the snapshotter's law of `snapU`, and
`bootstrapBackend`'s spec returning `isDataStoreU` (F4). The `TouchDirAll` calls use `BootFirstG`'s laws at the data
store's handle.

Defs tier: lemmas over the callees' specs, taken as hypotheses. -/
module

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

section pending
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (PENDING F4) **`bootstrapBackend(cfg, false)`** as `dataU.bootstrapBackend.spec`, the store's handle given back
(`ImgR.dataHandover.spec` takes it beside `backendU`). -/
abbrev walkP.bootstrapBackend.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (Q : DA → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreU γd ∗ D.openCertU γd ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q D.M }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bk : Loc) (err : GoInterface), RET (PairV #bk #err);
      ⌜err = GoInterface.nil⌝ ∗ D.isDataStoreU γd ∗ D.backendU γd bk ∗ ∃ d, Q d () }}

/-- (PENDING F2) **`cluster.Finalize(cfg, s)` at a first start, on the data store** (`bootstrap.go:584-599`): the
cluster's id set, its backend the open one (`SetBackend`), the learners checked; `FinP γd bkl be` is the data store's
tie of the record `bkl` to the backend `be` the cluster now names (`clusterBeOn`). -/
abbrev walkP.Finalize.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (FinP : GName → Loc → Loc → IProp GF) : Prop :=
  ∀ (U : BootURLs) (c s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
    (γd : GName) (bkl : Loc),
  sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U → bootGo.initMapOk U cfg.InitialClusterToken' →
  bc.nodeID' = bootGo.id cfg U →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      c ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗ D.backendU γd bkl }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err;
      c ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ D.backendU γd bkl ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ FinP γd bkl be) }}

/-- (PENDING F2) **`backend.Close()` on an error arm after the open** (`bootstrap.go:120, :130`). -/
abbrev walkP.backendClose.spec (D : DataUI GF) : Prop :=
  ∀ (γd : GName) (bkl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ D.backendU γd bkl }}
    (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

/-- (PENDING F2) **The snapshotter `bootstrapSnapshot` returns** (`bootstrap.go:242-286`): in the data directory's
`snap` directory. -/
abbrev walkP.snapU.law (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (ss : Loc),
    D.snapU γd ss ⊢ □ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ D.snapU γd ss

end pending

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

/-- (PENDING F4) **`bootstrapBackend(cfg, false)` at the member** (`BootFreshWalk.bootstrapBackend_member` over
`walkP.bootstrapBackend.spec`). -/
theorem bootstrapBackend_memberF (K : SkelK GF) (RH WH : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hS : walkP.bootstrapBackend.spec D cfg) (hop : IF_open.law K) (hcert : bootCert.law D)
    (hM : (↑memberUN : CoPset) ⊆ D.M) (d0 : DA) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        D.isDataStoreU γd ∗ memberInvU K RH WH cl id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bk : Loc) (err : GoInterface), RET (PairV #bk #err);
        ⌜err = GoInterface.nil⌝ ∗ D.isDataStoreU γd ∗ D.backendU γd bk ∗ bootPreU γd γc (openStep d0) }} := by
  iintro %Φ ⟨#Hpkg, #Hz, Hs, #Hmi, Hb⟩ HΦ
  iapply (hS γd (fun _ _ => bootPreU (GF := GF) γd γc (openStep d0))) $$ [Hs Hb]
  · iframe Hpkg Hz Hs
    isplitr [Hb]
    · iapply (hcert γd)
    iapply memberU_dataUpd K RH WH cl id γw γd γc γt γa d0 openStep hop D.M hM $$ Hmi Hb
  · inext
    iintro %bk %err ⟨%he, Hs, Hbk, %d, Hb⟩
    iapply HΦ
    iframe Hs Hbk Hb
    ipureintro; exact he

/-- **`bootstrap`'s first start over the unborn stores** (row G1; see the file header). -/
theorem bootstrap.wp_freshWalk (hC : walkF.callees (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    -- the member: K1's view, raft's mark, the names
    (K : SkelK GF) (RH : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA)
    -- the unborn stores (rows C1-C5, D1-D4) and their laws through the member invariant (rows A4-A7, D5)
    (W : WalUI GF) (D : DataUI GF)
    (hEx : walU.Exist.spec W cfg) (hUn : walU.Unsaved.spec W cfg) (hDis : walU.Discard.spec W cfg)
    (hCr : walU.Create.spec W)
    (hRm : dataU.removeBackendDurably.spec D cfg) (hBB : walkP.bootstrapBackend.spec D cfg)
    (hSn : dataU.bootstrapSnapshot.spec D cfg)
    (hTD : ∀ γd, bootFirstG.touchD.law cfg (D.isDataStoreU γd))
    (hTM : ∀ γd, bootFirstG.touchM.law cfg (D.isDataStoreU γd) (D.isDataStoreU γd) iprop(True))
    (FinP : GName → Loc → Loc → IProp GF) (hFin : walkP.Finalize.spec D cfg FinP)
    (hClose : walkP.backendClose.spec D) (hSnL : walkP.snapU.law D cfg)
    (hem : IF_removed.law K) (hdi : IF_discard.law K) (hop : IF_open.law K) (hcert : bootCert.law D)
    (hmk : IF_createMOk.law K) (hMW : (↑memberUN : CoPset) ⊆ W.M) (hMD : (↑memberUN : CoPset) ⊆ D.M)
    -- `bootstrap.spec`'s premises
    (Hidr : bootGo.idRaftOk cfg U) (Hune : bootGo.urlsNe U)
    (HU : bootGo.bootURLsPlain U) (Hfips : crypto.fips140.GodebugFips140Off)
    (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hlog : ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
        ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        W.isWalStoreU γw ∗ D.isDataStoreU γd ∗ memberInvU K RH (W.walHandedU γw) cl id γw γd γc γt γa ∗
        bootPreU γd γc d0 }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
            (bv : bootstrappedRaft) (bkl h ss be : Loc),
          b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
          ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss⌝ ∗ transport.peerRtOk bs.prt' ∗
          bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOn bc.cl' be ∗ FinP γd bkl be ∗
          D.isDataStoreU γd ∗ D.backendU γd bkl ∗ D.snapU γd ss ∗
          snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
          W.walHandleU γw h ∗
          walAbsU γw (1 : Qp).half
            (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
          snapAvailR γa 0 ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB)) }} := by
  have hClus := bootstrapCluster.spec_fresh hC.hClus
  have hRaft := bootstrapRaft.spec_fresh hC.hRaft
  wp_start as ⟨Htt, %Hpure, #Hzlg, -, -, #Hro, Hrauth, -, #Hnet, HLB, HIr, Hws, Hds, #Hmi, Hb⟩
  icases Hnet with ⟨%Hn, #Hnet⟩
  obtain ⟨Hcok, Hfresh, Hwb, Hdb⟩ := Hpure
  have Hnf : cfg.UnsafeNoFsync' = false := Hcok.2.2.2.2.2.2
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
  wp_apply (hTD γd cfg.Logger') $$ [Hds] as %terr Ht
  · iframe Hds; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hds⟩)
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
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htt
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  have Hfits : Fs.DirFits cfg.DataDir' := Hfresh.2.2.2
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := by have := Hfits.1; omega
  wp_auto
  -- `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (hTM γd cfg.Logger') $$ [Hds] as %terr Ht
  · iframe Hds; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hds, -⟩)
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
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htt
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- `bootstrapSnapshot(cfg)`
  wp_apply (hSn γd) $$ [Hds] as %ss ⟨Hds, Hsnap⟩
  · iframe Hds; try iframe #
  icases hSnL γd ss $$ Hsnap with ⟨#Hss, Hsnap⟩
  -- `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htt; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `wal.Exist(cfg.WALDir())`
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply (hEx γw) $$ [Hws] as %hb ⟨Hws, Hex⟩
  · iframe Hws; try iframe #
  try wp_auto
  -- `if haveWAL { … }`: on a named blank WAL, `Unsaved` → `(true, nil)`, `removeBackendDurably`, `Discard`,
  -- `haveWAL = false`; both paths join at `haveWAL` false, the data at some state
  wp_join (iprop(∃ d1 : DA, haveWAL_ptr ↦ false ∗ W.isWalStoreU γw ∗ D.isDataStoreU γd ∗ bootPreU γd γc d1))
    with [haveWAL Hws Hds Hb Hex] as ⟨%d1, haveWAL, Hws, Hds, Hb⟩
  · icases Hex with (%Hb0 | ⟨%Hb1, Hseen⟩)
    · exact absurd Hb0 (by simp_all)
    try subst Hb1
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
    · iframe DedicatedWALDirF
    wp_apply (hUn γw) $$ [Hws Hseen] as %ub %uerr ⟨%Hu, Hws, Hseen⟩
    · iframe Hws Hseen; try iframe #
    obtain ⟨rfl, rfl⟩ := Hu
    wp_auto
    wp_apply (removeBackendDurably_member (K := K) (RH := RH) (WH := W.walHandedU γw) (cl := cl) (id := id)
        (γw := γw) (γd := γd) (γc := γc) (γt := γt) (γa := γa) D cfg hRm hem hMD d0) $$ [Hds Hb]
      as %rerr ⟨%Hre, Hds, Hb⟩
    · iframe Hds Hb; try iframe #
    subst Hre
    wp_auto
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
    · iframe DedicatedWALDirF
    wp_apply (walDiscard_member (K := K) (RH := RH) (WH := W.walHandedU γw) (cl := cl) (id := id)
        (γw := γw) (γd := γd) (γc := γc) (γt := γt) (γa := γa) W cfg hDis hdi hMW d0.removed
        ⟨rfl, rfl⟩) $$ [Hws Hseen Hb]
      as %derr ⟨%Hde, Hws, Hb⟩
    · iframe Hws Hseen Hb; try iframe #
    subst Hde
    wp_auto
    wp_join_done
  -- `bootstrapBackend(cfg, false)`
  wp_apply (bootstrapBackend_memberF K RH (W.walHandedU γw) cl id γw γd γc γt γa D cfg hBB hop hcert hMD d1)
    $$ [Hds Hb] as %bkl %berr ⟨%Hbe, Hds, Hbk, Hb⟩
  · iframe Hds Hb; try iframe #
  subst Hbe
  wp_auto
  -- `bootstrapCluster(cfg, nil, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  wp_apply (hClus cfg U Hn prt Hfresh HU Hfips HiOk) as %c %cerr Hc
  · iframe #
  icases Hc with (%Hne | ⟨%Heq, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    wp_apply (hClose γd bkl) $$ [Hbk]
    · iframe Hbk; try iframe #
    iapply HΦ; iframe Htt; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `bootstrapStorage(cfg, backend, nil, cluster)`: `wal.Create` at the member (arm `R`)
  wp_apply hC.hInfo
  · iexact Hzlg
  iunfold clusterBuilt at Hcb
  icases Hcb with ⟨%ms, %lgc, %rp, %dp, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
    Hrmm, Hdg, Hdgv, Hml, Hvc⟩
  wp_apply (bootstrapStorage.wp_freshU hC.hMeta hC.hID hC.hWALDir K RH cl id γw γd γc γt γa W hCr hmk hMW cfg
      bkl c bc (DFrac.own 1) (DFrac.own 1) (bootGo.cid U cfg.InitialClusterToken') (openStep d1) (openStep_db d1)
      Hnf Hwne) $$ [Hc Hcid Hws Hb]
    as %sl ⟨%sto, %bw, %h, Hs, Hbw, %Hsto, Hh, Hwa, H0, Hc, Hcid⟩
  · iframe Hc Hcid Hws Hb; iframe #
  obtain ⟨hstob, hbw⟩ := Hsto
  have hbw' := hbw
  obtain ⟨hbwlg, hhw, hbww, hst, hents, hsnap, hmeta⟩ := hbw'
  -- `cluster.Finalize(cfg, s)`
  wp_apply (hFin U c sl bc sto bw γd bkl hstob hhw Hbc.2.2 HiOk Hbc.1)
    $$ [Hc Hs Hbw Hbk Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc]
    as %ferr ⟨Hc, Hs, Hbw, Hbk, Hfin⟩
  · iframe Hc Hs Hbw Hbk; iframe #
    iunfold clusterBuilt
    iexists ms, lgc, rp, dp
    iframe Hclg Hlid Hcid Hcbe Hmu Hver Hmem0 Hrm Hrmm Hdg Hdgv Hml Hvc Hlgok
  icases Hfin with (%Hne | ⟨%Heq, %be, Hdone, HFP⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    wp_apply (hClose γd bkl) $$ [Hbk]
    · iframe Hbk; try iframe #
    iapply HΦ; iframe Htt; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  iunfold bootClusterDone at Hdone
  iNamed Hdone
  wp_apply (hRaft cfg U c sto.wal' bc bw (DFrac.own 1) (DFrac.own 1) Hfresh.1 Hcok Hbc.2.2 Hidr Hune hhw hst
      hents hsnap) $$ [Hc Hbw Hrauth Hmem] as %rl ⟨%bv, Hr, Hraft, Hc, Hbw, Hmem⟩
  · iframe Hc Hbw Hrauth Hmem; iframe #
  -- the record
  iapply HΦ
  iframe Htt
  iright
  isplitr
  · ipureintro; rfl
  obtain ⟨bl, hB, hboot⟩ := Hlog
  have hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot := by
    rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ hB
  iexists _, sto, bw, bc, bv, bkl, h, ss, be
  rw [← Hbc.1]
  iunfold bootRaftRows
  iunfold bootClusterRows
  iframe
  isplitr
  · ipureintro; exact ⟨hstob, hbw, rfl⟩
  isplitr
  · iexact HprtOk
  isplitr
  · ipureintro; exact ⟨Hvs, hlog⟩
  isplitr
  · iframe Hcl Hrc Hrcd Hcid Hclg Hmembers
    ipureintro; exact ⟨Hclnn, Hbc.1, Hbc.2.1⟩
  iexact Hss

end walk

end Skel
end etcd_dist
end EtcdGrove
end Perennial

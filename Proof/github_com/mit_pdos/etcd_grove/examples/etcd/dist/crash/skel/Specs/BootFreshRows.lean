/- Lean-first (no Rocq counterpart).

**The rows `bootstrap` returns at a first start, over the unborn stores** (M1 G1/G2 interface; etcd-grove-d4 hSC,
2026-12-11; the lead's choice (b)). The walk (`bootstrap.go:52-158`, fork `ffcd2bf6`) proves them, and `NewServer`'s
fresh spec (G2, `bootstrap.specFresh`) takes them. They are `bootOkK`'s rows (`InvBoot.lean:366`) that do not depend on
the backend's or the WAL's representation, at the names `bootstrap` computes (`bootGo.id cfg U`, `bootGo.ctxs`,
`bootGo.dir`, `bootGo.cid`, `bootGo.ps` at `cfg.InitialClusterToken'`). The backend's rows are behind the data store's
`backendU`, the WAL's behind `walHandleU`; the cluster's tie to the backend (`clusterBeOn`) is `Finalize`'s on the
data store.

Defs tier: definitions only. -/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **The WAL record a first start's `bootstrapNewWAL` builds** (`bootstrap.go:910-913`): the configuration's logger,
no WAL read (`haveWAL` false, no hard state, entries, snapshot or metadata), the created WAL `h`. -/
def bootWalRecF [GooseExts] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bw : bootstrappedWAL) (h : Loc) : Prop :=
  bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.w' = h ∧ bw.st' = null ∧ bw.ents' = slice.nil ∧
    bw.snapshot' = null ∧ bw.meta' = null

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The raft record `bv` a first start's `bootstrapRaft` builds** (`bootstrap.go:606-645`, `raftConfig` `:656-669`):
`bootRaftBuilt` (raft's configuration at `bootGo.id cfg U`, the peers `bootGo.ps` and their contexts `bootGo.ctxs`, the
fresh `MemoryStorage` and the registry with it), with raft's names' voters those peers and the bootstrap log theirs
(`bootOkK`'s `Hraft`: `γ.vs = ps`, `srvBootLogOk ps γ.boot`). -/
def bootRaftRows (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (bv : bootstrappedRaft) : IProp GF :=
  iprop(bootRaftBuilt cfg U bv ∗
    ⌜γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot⌝)

end defs

section cluster
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cluster record `bc` after a first start's `bootstrapCluster` and `Finalize`, but its backend**
(`bootstrap.go:402-487`, `:584-599`): `bootClusterDone`'s rows but `HclBe` (the cluster's backend, `Finalize`'s
`SetBackend` on the data store), with this member's id `bootGo.id cfg U` and no remotes (`bootstrapNewClusterNoWAL`),
from which `bootOkK`'s `Hrms`, `Hrmsi`, `Hrms0` follow. -/
def bootClusterRows (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (bc : bootstrappedCluster) : IProp GF :=
  iprop("#Hcl" ∷ rnClusterOk bc.cl' ∗ "#Hrc" ∷ membership.isRaftCluster bc.cl' ∗
    "#Hrcd" ∷ srvClusterDir bc.cl' (bootGo.dir U cfg.InitialClusterToken') ∗
    "#Hcid" ∷ membership.clusterCid bc.cl' (bootGo.cid U cfg.InitialClusterToken') ∗
    "#Hclg" ∷ (∃ lgc : Loc, membership.rcLgAddr bc.cl' ↦□ lgc ∗ zapLoggerOk lgc) ∗
    "Hvcn" ∷ (∃ v : Loc, membership.rcVersionChangedAddr bc.cl' ↦ v) ∗
    "#Hmembers" ∷ ⌜membersDirOk (bootGo.memMap U cfg.InitialClusterToken') (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.dir U cfg.InitialClusterToken')⌝ ∗
    "%Hclnn" ∷ ⌜bc.cl' ≠ null⌝ ∗
    "Hmem" ∷ (membership.clusterMem bc.cl' (bootGo.memMap U cfg.InitialClusterToken') ∗
      membership.clusterVerTie bc.cl' restBootBk) ∗
    "%Hbc" ∷ ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil⌝)

end cluster

/-- **`bootstrap.spec`'s pure premises at a first start** (`bootstrap.wp_firstG`'s, which law (4)'s wrapper discharges
from the member's configuration and the cluster's start): raft's id among the URLs, the URLs non-empty and plain,
FIPS off, the initial map well-formed, raft's voters the peers `bootstrap` computes and the bootstrap log theirs, the
WAL directory the data directory's (`server/config/config.go:300-352`). -/
def bootFreshOk [GooseExts] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) : Prop :=
  bootGo.idRaftOk cfg U ∧ bootGo.urlsNe U ∧ bootGo.bootURLsPlain U ∧ crypto.fips140.GodebugFips140Off ∧
    bootGo.initMapOk U cfg.InitialClusterToken' ∧ γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧
    (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) ∧
    cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrap(cfg)` at a first start, over the realization's unborn stores** (G1's contract, a callee spec of G2's
`NewServer.wp_proofFresh`; `bootstrap.go:52-158`): from `codeFresh`'s stores' handles, the member invariant (raft's
mark `RHf`) and the boot thread's share, `bootstrap` returns the record with the rows of `bootRaftRows` and
`bootClusterRows` at the names it computes, `Finalize`'s tie of the cluster to the backend (the data store's `finU`),
the stores' handles, the code's WAL half at `made` and receipt 0 (the link `Lk.B ∗ ∀ γB, Ir γB` goes to the open); the
thread token on both arms. The walk ends before the handover (at `EtcdServer.Start`). Proved by
`bootstrap.specFresh_holds` (`skel/BootFreshWalkG.lean`). -/
abbrev bootstrap.specFresh (R : ImgR GF) (L : GooseLocalGS GF) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  -- the generation's local state for the triple is `atCtx L` (`L` itself is a local instance: shadowed here)
  letI : GooseLocalGS GF := atCtx L
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (γw γd γc γt γa γp γs : GName) (d0 : DA),
  R.cfgOk cfg → (R.FD L).cl = γ.cl → bootFreshOk cfg U γ →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ (R.FD L).openLinkU Lk γr k0 ∗ Lk.B ∗
      (∀ γB : backend.BNames, Ir γB) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
          (bv : bootstrappedRaft) (bkl h ss be : Loc),
        b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
        ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss ∧ bootGo.membersOk cfg U⌝ ∗ transport.peerRtOk bs.prt' ∗
        bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOnU bc.cl' be (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ∗ (R.FD L).finU γd bkl be Lk Ir cfg ∗
        (R.FD L).isDataStoreO γd ∗ (R.FD L).backendU γd bkl Lk γr k0 Ir cfg true ∗ (R.FD L).snapU γd ss ∗
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        (R.FW L).walHandleU γw h ∗
        walAbsU γw (1 : Qp).half
          (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
        snapAvailR γa 0) }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`; p2-su-err), for a peer `TLSInfo` of
which `T` holds (p2-mainlibs, 2026-12-28; `rafthttp.NewRoundTripper.specErrT`'s premise): at `fun _ => True` and `errNe` it
is `spec`. -/
abbrev bootstrap.specFreshErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp GF) (R : ImgR GF) (L : GooseLocalGS GF) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  -- the generation's local state for the triple is `atCtx L` (`L` itself is a local instance: shadowed here)
  letI : GooseLocalGS GF := atCtx L
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (γw γd γc γt γa γp γs : GName) (d0 : DA),
  R.cfgOk cfg → (R.FD L).cl = γ.cl → bootFreshOk cfg U γ → T cfg.PeerTLSInfo' →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ (R.FD L).openLinkU Lk γr k0 ∗ Lk.B ∗
      (∀ γB : backend.BNames, Ir γB) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
          (bv : bootstrappedRaft) (bkl h ss be : Loc),
        b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
        ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss ∧ bootGo.membersOk cfg U⌝ ∗ transport.peerRtOk bs.prt' ∗
        bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOnU bc.cl' be (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ∗ (R.FD L).finU γd bkl be Lk Ir cfg ∗
        (R.FD L).isDataStoreO γd ∗ (R.FD L).backendU γd bkl Lk γr k0 Ir cfg true ∗ (R.FD L).snapU γd ss ∗
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        (R.FW L).walHandleU γw h ∗
        walAbsU γw (1 : Qp).half
          (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
        snapAvailR γa 0) }}

/-- `spec` gives `specErr` at `errNe` and any premise `T` (which it does not use). -/
theorem bootstrap.specFreshErr_of_spec {R : ImgR GF} {L : GooseLocalGS GF} (h : bootstrap.specFresh R L)
    (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) : bootstrap.specFreshErr T errNe R L := by
  intro _ _ cfg U γ N Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hcl hok _
  exact h cfg U γ N Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hcl hok

end spec

end Skel
end etcd_dist
end EtcdGrove
end Perennial

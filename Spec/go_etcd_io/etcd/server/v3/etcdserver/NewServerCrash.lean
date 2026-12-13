/- `NewServer(cfg)` on a data directory a machine crash left: `NewServer.specC` (etcd-dist D6, spec
phase, 2026-11-24; `notes/etcd-dist-d6.md` §2). A third spec of `NewServer` (`etc/gen-link.py`'s
`<fn>+<S>`: `NewServer+C`, to be proved by `NewServer.wp_proofC`), not yet proved or linked.

**What it is.** `NewServer.specR` (the graceful restart) with the stopped image `srvDiskImageAt`
replaced by the crash image `srvCrashImageAt` (`InvCrashImage.lean`: the backend's index may be above
the WAL's commit, the WAL's read facts carried, the id's vacancy unarmed, any storage registry) and
`bootstrapRestartContract` by `bootstrapCrashContract` (its generalization to such images). (Bootstrap restart S5,
2026-12-03, twelfth session; approved, coordinator-E #50 7370266248) The crash contract is not a premise: it is proved
from `bootstrap`'s code (`bootstrap.specCrashContract`, the server Link's `wp_bootstrapCrashContract`), which the proof
takes, so the spec takes the deployment's names it is stated for (`γ.vs` the sorted boot peers, `id`'s, `dir`). The post
is `specR`'s word for word, beside raft's crash token of the vacancy `NewServer` arms (`nodeCrashTok`,
T4: the generation keeps it for its next crash, `nodeCrash`) and the snapshot directory's crash token
(`srvSnapKeep`, D-T7-2): the restarted incarnation's built part `srvBuiltR` at the restart's apply
state `restartKV ρ.rd.kv A`, the KV model of the backend's applied log `A` (which may now run past the
WAL's commit: the raft loop's replay of entries at or below the consistent index is skipped by the apply
thread, `applyEntryNormal`'s `index <= ci`; `notes/etcd-dist-d6.md` §4, the proof's main new step).

**One restart spec.** A graceful stop's image is a crash image (`srvDiskImageAt ⊢ srvCrashImageAt`:
unarm the vacancy, weaken `i ≤ σ.commit`; `walReadFacts σ` from the WAL's C6 or the graceful contract),
so `specC` subsumes `specR`, which can then be derived and retired. A first start stays `specG`
(`NewServer.lean`): Go takes the other branch of `bootstrap` (`haveWAL` false), and its post differs
(`srvBuiltG`, the lease-TTL row of a node `StartNode` made); the member's program reaches one or the
other by the files (`memberGen`'s two cases, `dist/crash/MemberGen.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootValues

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewServer(cfg)` on a data directory a crash left** (D6; see the file header): `NewServer.specR`
at the crash image `srvCrashImageAt` and `bootstrap`'s crash contract. -/
abbrev NewServer.specC : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    -- the image the crash left, at its witnesses (`srvCrashImage`'s)
    (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data)
    (mb : Membership) (M : GMap Loc MemStorNamesRec)
    -- (no-mode N3 m5a, 2026-12-06) the auth names, fresh (`srvAuthNamesFresh`), as `NewServer.specGAt`'s with auth on
    (γa : auth.AuthNames),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  -- the restarted names the stopped ones where the cluster sees them
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  -- (auth-lease S4, 2026-11-16) a cluster outside raft's no-snapshot mode (`RestartNode`'s)
  ¬ clusterNoSnap γ.cl →
  -- (no-mode N3 m5a) every server runs the auth applier (`kvInv`'s chain); the restart in the stop's scope, a
  -- deployment that never enables auth (`srvStop.scope`)
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false → ρ.rd.kv.au = false →
  ρ.rd.kv.lm ≠ .revocable →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  cfg.AutoCompactionRetention' = W64 0 →
  E₀.Nx = srvApi.kvNx ρ.rd →
  threadBound GF ≤ backend.rdPoolN →
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  γ.boot.length ≤ 2 ^ 60 →
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  netDirOk dir →
  peerURLsDir dir id U.peer →
  -- (fmt stage 1, 2026-11-24) the URLs within etcd's URL bounds (`NewServer.spec`'s)
  etcdURLsFit U.peer → etcdURLsFit U.client →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  -- (no-mode N3 m5a) the auth store's token configuration, as `NewServer.specGAt`'s with auth on (every server
  -- runs the auth applier); `time.Duration(cfg.TokenTTL) * time.Second`
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  -- what the crash contract covers: no forced new cluster, the WAL in the data directory's
  -- dedicated WAL directory (wal-link P2)
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  -- (AR-10, bootstrap restart S5, 2026-12-03) the image's storage registry empty (fresh after a crash;
  -- `bootstrapCrashContract`'s premise)
  M = ∅ →
  -- (G7, bootstrap restart S5, 2026-12-03) the backend file exists when the image is in the `.snap.db`
  -- recovery's window (`bootstrapCrashContract`'s second case)
  (uint.nat i < σ.b → D ≠ ∅) →
  -- (bootstrap restart S5, 2026-12-03, twelfth session; approved, coordinator-E #50 7370266248) the deployment's names
  -- as `bootstrap.specCrashContract` takes them (at `ps := γ.vs`): `bootstrap`'s crash contract is proved from its code
  -- (`bootstrapCrashContract_of_core`), so the proof gets it from `#Hpkg` in place of a premise `#HbootC`
  γ.vs = bootGo.ps U cfg.InitialClusterToken' →
  γ.vs ≠ [] → γ.vs.Nodup → W64 0 ∉ γ.vs → id ∈ γ.vs → srvBootLogOk γ.vs γ.boot →
  id = bootGo.id cfg U → bootGo.idRaftOk cfg U →
  (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ -- (no-mode N3 m5a) the auth names' fresh authorities
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- (bootstrap restart S5, 2026-12-03) `bootstrap`'s graceful contract, on a data directory a stop left: a crash
      -- image that is a graceful one carries the graceful files (`srvFilesCH`), not the crash contract's (`srvFilesRTA`
      -- at a named area with its share), so that case restarts through this one (`NewServer.wp_proofC`). (Twelfth
      -- session) The crash contract is no longer a premise (`#HbootC`): the proof has it from `#Hpkg`.
      "#HbootG" ∷ bootstrapRestartContract cfg U γ id N dir ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      -- the image the crash left, in the configuration's data directory
      "Himg" ∷ srvCrashImageAt γ ρo id cfg.DataDir' S σ i A D mb M ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      -- this incarnation's names, fresh (the caller allocates them per incarnation)
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      -- the cluster's KV invariant (the caller has it at `ρo`: `kvInv_restartNames`)
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      -- (#90 R2, coordinator-E #84 7645143748) the member's tie to the cluster's KV-names pin, for `isServerReqM`
      "#Hktie" ∷ srvKvTie ρ.rd.raft.raft ρ.rd.kv ∗
      -- (lease 7(b) Phase B, 2026-12-11) every listed peer URL answering the raft protocol (`peerAddrsOk`;
      -- `rafthttp.memberNet`'s), for the request path's `srvPeersOk`
      "#Hpao" ∷ peerAddrsOk γn ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      -- (T4, 2026-11-24, lead's decision) raft's crash token of the vacancy `NewServer` arms
      -- (`nodeVacant_arm`), for this generation's own next crash
      (∃ x, nodeCrashTok γ.cl id x) ∗
      -- (D-T7-2, 2026-11-25, approved on #50) the snapshot directory's crash token (the image's
      -- `snapDirKeep`; the server keeps the handle), for the same next crash
      srvSnapKeep γ id cfg.DataDir' ∗
      ((⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data),
          -- (R3-34 S2, 2026-11-29) the restarted apply state and backend data: the image's, or, after the
          -- `.snap.db` recovery (a revived WAL snapshot above the image's index), the snapshot file's, a
          -- longer committed log
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length))⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part's restart form, at the restart's apply state (the KV model of `A`)
          srvBuiltR γa srv γA ci TM E ρ ρ.rd
            (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk))
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
          -- the lease subsystem's part, its lessor's history from the snapshot `NewLessor` recovers
          -- of the image's `lease` bucket (CP2 review finding 2: a first start's is empty)
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          srvStop.keep srv cfg E γrn γk) }}

end spec

end EtcdGrove
end Perennial

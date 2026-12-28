/- `NewServer(cfg)` at a restart: `NewServer.specR` (restart S6, 2026-11-13; D1). Moved out of
`NewServer.lean` (2026-11-14, restart S6 B2, a form) into a file of its own, as a second spec of
`NewServer` (`etc/gen-link.py`'s `<fn>+<S>`: `NewServer+R`, proved by `NewServer.wp_proofR` in
`Proof/.../NewServerR.lean`). The text is unchanged. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootAuth
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestartGraceful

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

/-- **`NewServer(cfg)` at a restart** (restart S6, 2026-11-13; D1, approved by the user via
etcd-grove-81, 2026-11-12; `/shared/tmp/restart-s56/plan.md` §2.1; linked since 2026-11-14, `wp_NewServerR`
in the server's `Link.lean`, but used by no closed theorem: S7/S8 link it through
`BuildServer.specRestart`). The same binary started again on the data directory its own
earlier incarnation left at a graceful stop (`HardStop.spec`'s `srvDiskImage`, at its witnesses: the
stopped incarnation's request names `ρo`, the durable raft state `S`, the WAL's records `σ`, the
consistent index `i`, the applied log `A`, the backend file's data `D`, the membership `mb` at `i`,
the storage registry `M`), in the stop's scope: auth off (`srvStop.scope`), at any compaction retention (M6b-1, 2026-12-10).
`NewServer.specG false false` with these changes:
* binders: `ρo` and the image's witnesses; no `ctxs` (a restart has no peers, `RestartNode`) and no
  `γd` (the snapshot directory's invariant is the first start's, in the image);
* pure premises: `restartNames ρo ρ` (the restarted names agree with the stopped ones where the cluster
  sees them: raft's names, the KV invariant's fields, the claims); `bootCfgFresh` dropped (not a new
  cluster), `cfg.ForceNewCluster' = false` and `cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'` (what the
  restart contract covers; a first start's `wal.bootRes` holds the latter; wal-link P2, until then `""`); the modes' premises at `on = false`;
* the boot rows: `bootstrap`'s graceful restart contract (`bootstrapGracefulContract`) in place of the first
  start's; the image (`srvDiskImageAt`) in place of the fresh data directory (`wal.bootRes`), the node's
  boot token, durable state and vacant id (`Hnboot`: the image holds `raftState γ.cl id S` and
  `nodeVacant`), the storage registry's empty authority (the image holds it at `M`) and the snapshot
  directory's ghost map (the image holds the first start's invariant); (restart3 A1, 2026-11-15) no
  restart-only rows (until then `srvRestartRows`, D3: row 4 `rnSnapTermAbove`, true of Go, and row 1
  `srvWinPend`, false on a disclosed class; both deleted with the fork's window guard);
* the post: the built part's restart form (`srvBuiltR`, its law `srvBuiltR_C` to `start`'s
  `isServerBuiltC .off`) at the restart's apply state (`restartKV ρ.rd.kv A`: the KV model of `A`)
  and some snapshot term `at₀`, in place of `srvBuiltG` and `srvBuildGap`; no lease-TTL row
  (`leaseTTLRowR`, a first start's: Q37 (a)); the auth-on conjunct gone; (CP2 review finding 2,
  2026-11-13) the lease subsystem's part with its lessor's history starting at the snapshot
  `NewLessor` recovers from the image's `lease` bucket (`lease.srvInvAt`: the bucket's records `recs`,
  one fresh lease of `ls` each, their TTLs raised to the lessor's minimum `mt`; `NewLessor.spec`'s
  post), in place of `lease.srvInv`'s empty first snapshot, false at a restart of a cluster that
  granted a live lease; the rest `specG`'s.
(R3-34 S2, 2026-11-29, `notes/specs-only/ledger.md`) The apply state and the lessor's records are at some
`A'`, `D'`: the image's `A`, `D`, or, when the WAL's snapshot is above the image's index (a revived dangling
record) and `bootstrap` recovers its `.snap.db`, the snapshot file's, a longer committed log. -/
abbrev NewServer.specR : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    -- the stopped member's image, at its witnesses (`srvDiskImage`'s)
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
  -- the auto-compactor's configuration against the cluster's retention (`v3compactor.bootCfg`: off, or on in
  -- revision or periodic mode; M6b-1 step 4, 2026-12-10: until then off, retention 0)
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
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
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  -- (no-mode N3 m5a) the auth store's token configuration, as `NewServer.specGAt`'s with auth on (every server
  -- runs the auth applier); `time.Duration(cfg.TokenTTL) * time.Second`
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  -- what the restart contract covers: no forced new cluster, the WAL in the data directory's
  -- dedicated WAL directory (wal-link P2)
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ -- (no-mode N3 m5a) the auth names' fresh authorities
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- `bootstrap`'s contract on the stopped member's data directory
      "#HbootR" ∷ bootstrapGracefulContract cfg U γ id N dir ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      -- the stopped member's image, in the configuration's data directory
      "Himg" ∷ srvDiskImageAt γ ρo id cfg.DataDir' S σ i A D mb M ∗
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
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data) (k0 : Nat),
          -- (R3-34 S2, 2026-11-29) the restarted apply state and backend data: the image's, or, after the
          -- `.snap.db` recovery (a revived WAL snapshot above the image's index), the snapshot file's, a
          -- longer committed log
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length))⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part's restart form, at the restart's apply state (the KV model of `A`)
          srvBuiltR γa srv γA ci TM E ρ ρ.rd k0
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
          -- (no-mode N3 m5a) the auth store, as a first start's (`MemberDir.srvServed`'s)
          □ srvAuthStoreOn srv E.authMode E.RD ∗ srvRootAuthAt srv E.authMode ∗
          srvStop.keep srv cfg E γrn γk }}

end spec

end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

**DRAFT (the one-spec plan, `notes/etcd-one-spec-plan.md` §2 "The dist axiom: ONE"; CS-2 2026-12-02): the dist
instance of the canonical `NewServer` spec's fresh arm**, `NewServer.specArmF_dist`: `NewServer.specG_distK`'s text
(`NewServerDistK.lean`: `specG_dist` plus the keeps with AR-3's ties and T1's token, the loop in keep mode) with the
k8s line's guard `"%Haufit" ∷ ⌜on = true → authRecordsFit⌝` (KC-8, `k8s-crash-scope/2026-12-01`'s `NewServerDist.lean`;
AR-4's caveat), the restated `NewServer_dist` text the plan proposes for its fresh arm. **A definition only: no
axiom asserts it; `NewServer_dist.wp_proof` and its text are unchanged.**

CS-3 (2026-12-02; AR-6's N1-N3, `/shared/tmp/ar6/verdict.md`): the keep row is written as the named `srvKeepRow`
(`DataDir.lean`), so the scratch-check lemmas apply to the text as written; the crash arm `NewServer.specArmC_dist`
(`NewServerCDist.lean`'s `specC_dist` with `NewServer.specArmC`'s edits, `authRecordsFit` unconditional) and the
dispatch `NewServer.specCanon_dist ds on cmp` are here; and the corollaries `NewServer.specCanon_dist_G`
(`specCanon_dist .fresh on cmp → specG_dist on cmp`) and `NewServer.specCanon_dist_C` (the crash arms at auth off →
`specC_dist`) are proved, so today's hypotheses follow from the restated text. Open: the
`etc/dist-axiom-diff-allow.txt` `pair` (the guard has no in-process counterpart: the in-process proof passes
`authRecordsFit` to `auth.NewAuthStore.wp_proof`, whose premise is unconditional, at either mode); AR-6's N2 remark
that the crash arm's text should show the auth mode pinned across a restart (the image is at `γ.authOn`,
`srvImageM γ.authOn γ`; the arm keeps `authRecordsFit` unconditional, so no guard depends on it).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnK
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDistK
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerCDist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftS

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
-- (restated) the file extension, for the durable spine `osSpineDur` (a member machine has it: `etcdNetExts_hasFs`)
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewServer(cfg)` on a member machine, with the crash keeps of a first start, over the keep rows** (DRAFT: the
dist instance of the canonical spec's fresh arm; see the file header), in the auth mode `on` and the compaction mode
`cmp`. (CS-8, 2026-12-02, etcd-grove-03's option (ii)) The rows that depend on where the run's crash keeps live are
parameters, so that one text has two instances: `Pre cfg γ id ρ γd`, the precondition's keep-dependent rows (the WAL's
slot, raft's durable state and vacancy, the snapshot map's authority); `Ok cfg γ id γrn`, the success post's keep row;
`Err cfg γ id`, the error post's. Today's arm `NewServer.specArmF_dist` is the instance with the rows in the triple
(`srvKeepRow` on success); the crash-aware law `NewServer.crashAware_dist.law` the instance with the rows in the keep
slot `srvKeepInv`. -/
abbrev NewServer.specArmF_distK [π : Net.NetProtoGS] (on cmp : Bool)
    (Pre : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → ReqNames → GName → IProp GF)
    (Ok : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → RNNames GF → IProp GF)
    (Err : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    -- the raft network's names (#84 S4: the caller's, as `NewServer.specGAtA`'s) and the URL directory
    (γn : NetNames GF) (dir : w64 → List GoString)
    -- (2026-10-26, D22 J2, R-loc) the member's snapshot directory's names (`SrvRaft.snapLoc`;
    -- raft's `RaftNames.reSnapLoc` until 2026-10-27)
    (γd : GName)
    -- (2026-11-04, the lease-expiry plan's Part C) the cluster's lease mode, the caller's choice
    (m : lease.Mode)
    -- (F7, P-A1, 2026-11-26) the member's auth names, the caller's (the start's per-member allocation)
    (γa : auth.AuthNames)
    -- (F2, P-L1, 2026-11-26) the member's lessor name, the start's choice (`DistView.ls mid`)
    (γl : GName),
  -- the read names: at the cluster's raft names, the start log empty, the start index `0`; the
  -- cluster static, as raft's static mode until 2026-10-27 (the conf-change policy then, now the
  -- KV invariant's `ccLogOk`); the KV's start values, its certificate map the store's
  -- (2026-10-30, the repair: raft's one mode; until then the cluster static, `γ.dyn = false`)
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  -- (2026-10-30, the repair, P9) the cluster's conf entries decided by the server's rule
  -- (`srvClusterBoot_alloc`'s; what `rnEnvOk` asks of the raft node's environment)
  γ.rule = srvRule (W64 0) γ.boot →
  -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode,
  -- `SnapshotCatchUpEntries` at least `2^48`, the receipts' bound below (the log compacted at index
  -- `1` only)
  (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain on false false →
  ρ.rd.kv.log0 = [[], []] →
  -- (M2's apply side, item 14') the KV names' compaction mode the stand-in's
  ρ.rd.kv.cmp = cmp →
  -- the configuration (`mvcc.New`'s premise on the batch limit: unit N1, 2026-10-17;
  -- `nonissues/etcd-compaction-negative-batch-limit.md`)
  -- (sweep repairs 1, R1-2: the logger, until then `cfg.Logger' ≠ null` here, is the precondition's
  -- `zapLoggerOk cfg.Logger'`)
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  -- (2026-10-30, `notes/keylen.md`) the request limit (`MaxRequestBytes`) below the clients'
  -- model's key bound, with the gRPC overhead (`v3rpc.etcdMaxRequestBytesOk`): a scope
  -- restriction, the code accepts any limit; etcd's default (1.5 MiB) meets it
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  -- (2026-10-31, `issues/etcd-txn-nested-depth-apply-panic.md`) the transaction budget
  -- (`MaxTxnOps`) within protobuf's recursion limit (`v3rpc.maxTxnOpsOk`: at most 4999): a scope
  -- restriction, the code accepts any budget and from 5000 on one nested transaction panics every
  -- member's apply; etcd's default (128) meets it
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  -- the auto-compactor's configuration against the KV's compaction mode and the cluster's retention
  -- (the compactor's slot, `v3compactor.bootCfg`: off in either mode, or on in compaction mode in
  -- revision or periodic mode; K1 of `notes/k8s-compactor-plan.md`, 2026-11-04, the user's approval;
  -- until then inline, the compactor on exactly in compaction mode)
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' cmp ρ.rd.kv.cret →
  -- compaction with auth off (M2's scope; a coupling of the auth mode and the KV's)
  (cmp = true → on = false) →
  -- the stand-in's mode the server's (`envAgree`'s `E.γ.cm = E.cmp` reads it off the post)
  E₀.cmp = cmp →
  -- (R8, 2026-11-07) the stand-in's KV witness the server's at the read names (`srvKVInvsM`'s
  -- `E.Nx = kvNxM on ρ.rd`, `srvApi.kvNx` per mode, which `envAgree`'s `E.Nx = E₀.Nx` reads off the post)
  E₀.Nx = srvApi.kvNx ρ.rd on →
  -- the logic's thread bound (D17: the adequacy theorem's `T`, its caller's choice; J8a-6,
  -- 2026-11-01, the user's decision: `2 ^ 28` (until then `2 ^ 31`), the transport's pool of `lgMu`
  -- reader slots, a thread pool, having `2 ^ 28` of them; the backend-auth-split stage, 2026-11-02:
  -- written `backend.rdPoolN`, the backend's pool of readers being as large)
  threadBound GF ≤ backend.rdPoolN →
  -- the time-receipt bound (D19b: the adequacy theorem's step bound `N`, its caller's choice):
  -- the id generator issues fewer than `2 ^ 48` ids; the apply thread takes at most `N` of the
  -- `N + 7` write tokens `bootstrap` gives (the write budget `srvWTPool`)
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  -- (2026-10-30, the repair: snapshots allowed, the user's decision) no run-length premise (until
  -- then `receiptBound ≤ SnapshotCatchUpEntries + 1`, which kept the compaction at index `1`)
  -- (D19b stage 5) the bootstrap log (one conf change per initial peer) shorter than `2 ^ 60`:
  -- with the receipts, raft's indices fit `MemoryStorage.Append`'s `2 ^ 61` (`rnLogFits`)
  γ.boot.length ≤ 2 ^ 60 →
  -- (D21e (A), stage M4) the member's prefix in the cluster's claims is its member id's
  -- (`NewGenerator`'s `uint16(id) << 48`), and the claimers' facts at it are the server's
  -- (`srvFloorFact`, unit V2)
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  -- (2026-10-24, rafthttp stage 6d) the network's directory well formed
  netDirOk dir →
  -- (2026-10-27, D22 J-T, W8) the member's configured peer URLs its directory URLs (what its
  -- transport sends in `X-PeerURLs`)
  peerURLsDir dir id U.peer →
  -- (fmt stage 1, 2026-11-24, #9's decision 7126397740, 2) the member's peer and client URLs within
  -- etcd's URL bounds (`etcdURLsFit`: at most `etcdURLCountMax` URLs of at most `etcdURLLenMax`
  -- bytes, each `http://host`), for the `strings.Join`s of their strings (`publishV3`'s log lines,
  -- the transport's `X-PeerURLs`); (M1 and F7, 2026-11-26) restored here: this statement was copied from
  -- `specG` before `specG` took the premise (`notes/axiom-review/dist-axiom-diff.md`, `f7-diff-vs-inprocess.md`)
  etcdURLsFit U.peer → etcdURLsFit U.client →
  -- (2026-11-03, the final whole-`bootOk` review's S2 and M2; slots of the slot convention,
  -- `notes/spec-first-plan.md`) the raft node's condition on the configuration (a positive
  -- heartbeat, a scope restriction: `raftNode.bootCfg`), and the transport's on its directory, of
  -- raft's peers (the members it names exactly raft's, at most `peersMax`: `rafthttp.bootCfg`, a
  -- coupling the transport owns)
  raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
  -- (the auth plan's E2i) with auth on, the simple token provider with a positive TTL that fits
  -- `time.Duration(cfg.TokenTTL) * time.Second`
  (on = true → cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧
    uint.Z cfg.TokenTTL' < 2 ^ 32) →
  -- (2026-11-04, the lease-expiry plan's Part C; the slot convention) the lease subsystem's boot
  -- premise at the mode `m` (`lease.bootCfg`, `LeaseApi.lean`): the KV names' grant flag the mode's,
  -- in a granting cluster no lease expiring, in either auth mode (auth-lease S3c, 2026-11-15: until
  -- then with auth on no lease granted, lease-grant 2.13) (and
  -- until the lease-expiry plan's S2–S4, 2026-11-05, the open cases, `srvGrantOpen`; lease-grant
  -- D2); until 2026-11-12 also the lessor's checkpointer's effects (the opaque `ckptEffectsOk`,
  -- `NewLessor`'s premise; D14e, unit N4), deleted: no checkpointer is installed (`Hlcp`), so it
  -- covered no call
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m on →
  -- (2026-11-03, the whole-`bootOk` review, A and C) what `bootstrap`'s contract asks: the
  -- configurations it covers (`bootCfgOk`, `bootCfgFresh`: a mappable quota, a batch
  -- limit the backend's model admits, no bootstrap defragmentation, raft's timing, a new cluster, no
  -- discovery service, valid UTF-8 member names; scope restrictions, the code accepts more) and a
  -- write budget past `bootstrap`'s own write-backs (`bootWB`)
  bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
  -- (2026-10-27) the `MemoryStorage` registry the cluster's storage model's (`srvStor γ`)
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      -- (2026-11-02, the backend-auth-split stage) the constructing thread's token, given back:
      -- for the pooled readers of the next stage
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      -- (stage B3, 2026-11-12) the lease checkpointer off: `NewServer` installs none, so `le.cp`
      -- stays nil (`NewLessor.spec`, `lease.lessor.Renew.spec`); `NewDefaultServerFeatureGate` gives it
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- `bootstrap`'s contract (D13b)
      -- (M2's item 15, stage B3) at `N` write tokens in both modes (until then `N + N` in
      -- compaction mode, `N` more for the compaction's own stock, `srvCmpStock`)
      "#Hboot" ∷ bootstrapContract cfg U γ id ctxs N dir ∗
      -- (sweep repairs 1, R1-2, L4) the configured logger a zap logger (what `bootstrap`'s contract
      -- takes; until then `cfg.Logger' ≠ null`, which a zero `&zap.Logger{}` meets)
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      -- (sweep repairs 1, R1-4b, B4) `ETCD_VERIFY` off for the run, from program start (what
      -- `bootstrap`'s contract and the snapshot path's `OpenSnapshotBackend` take)
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      -- (D19r (B), (F)) what `bootstrap` takes: the configuration's URLs, read-only, and the
      -- storage registry's authority, empty (the caller allocates it)
      "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      -- (2026-11-03, the WAL's API, change 6; its slot) the member's WAL directory fresh: a first start
      -- (CS-8) the keep-dependent rows: today's instance has here the WAL's slot `wal.bootRes cfg`, this node's
      -- durable state at `RaftState.init` and its vacant id (`StartNode`'s), and the snapshot map's authority
      "Hrows" ∷ Pre cfg γ id ρ γd ∗
      -- the cluster's (the node API's allocation, 2026-10-27): this node's boot token, of the
      -- peers `γ.vs` with the contexts `ctxs`
      "Hnboot" ∷ nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      -- (D21e (A), stage M4) the cluster's resources, allocated once (`srvClusterBoot_alloc`):
      -- the claims (with the reserved id `0`, D19c), the proposals' mint, the read contexts;
      -- and the member's share: its prefix's entry and slots (`idShare`), `2 ^ 48` of raft's read
      -- credits (`srvMemberBoot_alloc`)
      -- (R2c, 2026-11-02) by incarnation key: the cluster's claims at the server's facts' family,
      -- the member's key registering its store's index (the claim facts' parameter)
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      -- (2026-10-30, the repair: no read credits, raft's `ReadIndex` takes none)
      "Hids" ∷ idShare ρ.ids ∗
      -- (linkv-txn stage B1, 2026-10-20) the member's entry of the registries' map, for `start`
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      -- the names chosen before the call (D13a), fresh
      -- (strict M1, 2026-11-06, the draft's `newServerStoreFreshA`) the server's names of the
      -- store's state fresh (until then mvcc's `idxFresh E₀.γ.idx`), and the KV certificates' map
      -- the read names' (until then the store's, `ρ.rd.kv.cok = E₀.γ.cok`)
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      -- the KV invariant at the bootstrap log (D19g (a): allocated with raft's ghost state,
      -- whose standing update `noopAu` it gives, `srvRaftBoot_alloc`)
      "#Hkvinv" ∷ kvInvM on ρ.rd.raft ρ.rd.kv ∗
      -- (D21 M2, 2026-10-19) the raft network, whose payload is the server's (`srvNet`) and
      -- directory `bootstrap`'s (until then the named premise `transportEffectsOk`); (2026-10-24,
      -- rafthttp stage 6d) its HTTP side ready (until then the member's slot, `netSlot γn id`)
      -- (#84 S4, 2026-12-04) the network's HTTP side, as `NewServer.specGAtA`'s: the streams' registry and every
      -- other member's host registered with raft's protocol (`netHttpOk`; the start's `peerAddrG`, set once per address
      -- by `http.http_set_proto`), at names whose payload is the server's and directory `bootstrap`'s (until then the
      -- peer addresses' opaque `httpAddrAt γ pid a` and `noProxyEnv`, with `γn` the post's)
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      -- (2026-10-26, D22 J2, R-loc) the member's snapshot directory, empty, at the names the
      -- cluster gives the member (raft's `RaftNames.reSnapLoc` until 2026-10-27; until then `NewServer` allocated it,
      -- `snapDir_alloc`; 2026-10-27: at the server's `SrvRaft.snapLoc`). This is the ghost map's
      -- authority only; the directory itself is `bootOk`'s `Hsfree` (its snapshot names, free) and
      -- `Hsdo` (`snap.snapDirOwn`, restart S6a M1; claim #34, 2026-11-23: the claim on its other names),
      -- which the directory's invariant keeps with this map (`snapDir_init`); `snapDir_alloc` is deleted.
      -- (F1, 2026-12-04, coordinator-E's OK on #50 7402337024) It carries the no-directory fact (no name of the claim
      -- but `.touch` a directory, in every crash keeping its committed entries), which the constructor keeps: it makes
      -- no directory under `member/snap` (`snap.New` and the invariant take the claim as it is).
      -- (CS-8) the map's authority `ghostMapAuth γd 1 ∅` is one of the rows `Pre`
      "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗
      -- the named premises of the constructors' axioms (D14e, unit N4): the auth store's record
      -- bound (until 2026-11-12 also the lessor's checkpointer's effects, through `lease.bootCfg`);
      -- (KC-8, 2026-12-02) with auth on only: the cluster view's admin requests all need auth on
      -- (`Auth_*_dist`'s `Γ.auth = true`), so an auth-off store stays at its boot contents.
      -- Keep it so (AR-4's caveat C2, 2026-12-02): if an Auth entry of `etcdSvc` is written for
      -- `Γ.auth = false` (as `etcdSvcRest` retires entry by entry, `notes/etcdsvc-b.md`), or a mode-off
      -- proposal form (`reqPropOkM false`, `reqPropOk`) admits admin kinds, this premise must return,
      -- unconditional (`authRecordsFit`) or indexed by the workload
      "%Haufit" ∷ ⌜on = true → authRecordsFit⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      -- (D22 S-j2, 2026-10-20; an environment assumption the user approved) bbolt's `Open`
      -- succeeds on the database files the server opens after its start (`storage.OpenBackend`'s
      -- axiom: its goroutine panics otherwise), for `applySnapshot`'s snapshot backend; kept by
      -- the server's snapshot path once S-j wires it in (today nothing opens one)
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      -- (2026-10-29, the `axiom` skill's `notes/axiom-review/openbackend.md`; the user's decision)
      -- the configuration's quota is one bbolt can map (`storage.openMmapOk`: `OpenBackend`'s
      -- goroutine panics otherwise, `nonissues/etcd-quota-backend-bytes-mmap-panic.md`), for the same
      -- snapshot backend
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      -- `NodeStartSpec`'s trust-boundary premises: none left, as in `specG` (merged into the integration
      -- line, 2026-11-25: `rnNewStorageOk` proved by wal-nostorageok; `rnLoggerZapOk`, `rnTimeoutDetectorOk`
      -- now `newRaftNode`'s callees' trust-boundary specs, hprem-axioms)
      -- the packages' init facts `start` needs
      "#Hcci" ∷ context.isClosedchanInit ∗
      -- (F2, P-L1, 2026-11-26) half of the lessor name's ghost map authority at `∅` and the start's slot holding
      -- the other half: `NewLessor` makes the member's lessor at `γl` (`lease.NewLessor.specAt`) and publishes its
      -- history law in the slot (as `NewServer.specGAt`'s `Hlslot`)
      "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      -- (F7, P-A1, 2026-11-26) with auth on, `γa`'s fresh authorities, the caller's
      "Hγa" ∷ (if on then authNamesFreshD γa else iprop(True)) }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      -- (D3-2, AR-1's C2) the error arm claims no keep: `bootstrap` can fail before `wal.Create` (and before the
      -- `TouchDirAll`s), where no WAL and no durable `member/snap` exist; what a failed first start leaves for the
      -- generation's next crash is the open item B4's (the packet's §4)
      -- (CS-8) the error arm's keep row `Err` (today's: none)
      ((⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ Err cfg γ id) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF),
          -- (the auth plan's E3zb, 2026-10-28) with auth on, the mode `.on γa` (`Start.spec`'s at `.on γa`;
          -- F7, P-A1: at the caller's `γa`)
          -- (dist) the member's network names, with the in-process network's payload and directory
          -- (F2, P-L1) the member's lessor at the start's name
          ⌜envAgree E E₀ ∧ E.authOn = on ∧ (on = true → E.authMode = .on γa) ∧
            mvcc.api.mvccLeases E.γ = γl⌝ ∗
          -- (per-type stage B2, 2026-11-11, r5 §4.2) the raw serving stocks: the revocation's built
          -- part, the gRPC run pool's store tokens with `bemu` slots
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- (D22 J1b, 2026-11-01, the user's decision) the KV's closer and the backend file's
          -- directory entry are in the built part (`srvSnapBoot`'s `srvSnapRes`)
          -- (D3-2, AR-1's fix (A)) the built part in keep mode: `srvBuiltG`'s rows, the raft loop's WAL share
          -- without the stop's token, which `srvDurKeep` holds (`srvBuiltGK`, `ServerOnK.lean`)
          srvBuiltGK on srv γA ci TM E ρ ρ.rd (srvErM on ρ E₀ (W64 0) (W64 0) (bootKVOf on) id (srvTrKey γn γk) (srvTrStopK γk))
            γrn b (W64 0)
            (W64 0) (bootKVOf on) N ∗
          -- (D17d, 2026-10-18) `run`'s snapshot contract, from the storage's snapshot token
          srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
          -- (D19g (b), 2026-10-18) what serving needs: `v3rpc.Server`'s configuration fields and
          -- watchable store, the progress interval's field, `v3rpc.Server`'s `bemu` slot and
          -- `Start`'s two `lgMu` slots (until per-type stage B3, 2026-11-11, also 64 request slots:
          -- the gRPC runs borrow the run pools, `srvRunPool`)
          srvServeBuilt srv E cfg ∗
          -- (D19i part 2) the storage version monitor's backend access
          srvSVRes srv E ∗
          -- (audit B4a, D19m) the hash and downgrade monitors' configuration fields and
          -- `monitorDowngrade`'s `lgMu` reader slot
          srvMonitorCfg srv cfg ∗
          -- (2026-10-23) the right to close `readych`, for `publishV3`
          srvReadyCloser srv E ∗
          -- (D21 M5, 2026-10-19) the server is member `id` of the network `γn`, its transport
          -- started there: what `RaftHandler` takes, to serve the member's raft handler;
          -- (2026-10-24, rafthttp stage 6d) a reader's token of the transport (`CutPeer`,
          -- `MendPeer`) and what each request the handler serves borrows (`http.Serve`)
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
          -- (until per-type stage B3, 2026-11-11, also 64 of the store's reader tokens for the
          -- watch service, `srvWatchReaders`: the watch loops borrow the run pool)
          -- (2026-11-04, the lease-expiry plan's Part C; the slot convention) the lease
          -- subsystem's part (`lease.srvInv`, `LeaseApi.lean`): (until auth-lease S3c, 2026-11-15,
          -- with auth on its lessor finding no lease, E3zb) the peers' round tripper and the lessor's reader side (K7),
          -- the lessor's reader pool (the lease-src plan); until then four conjuncts here
          lease.srvInv on srv E m ∗
          -- (2026-11-05, the lease-expiry plan's E3 (c) stage 2) the lease-TTL row's raft part at
          -- the peers (`leaseTTLRowR`, `LeaseRead.lean`): the member id, the node `StartNode` made
          -- (a first start), every committed configuration the boot's
          leaseTTLRowR srv γ.vs ∗
          -- (authkv's Main, 2026-10-30) the TLS fallback's configuration field, the
          -- configuration's (`srvTLSId_false` refutes the fallback when it is `false`), and with
          -- auth on the auth store's cost field (`BcryptCost()`'s) and (C1's A4, 2026-10-31) its
          -- `Authenticate` side at the server's reader resource (`srvAuthStoreOn`)
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ (⌜on = true⌝ → srvAuthStoreOn srv E.RD) ∗
          -- (the restart plan's R2b-3d; 2026-11-05, the stop's slot, `StopApi.lean`: until then
          -- inline, `srvStopKeep`, `srvTrKeyOf`, the auth-off `srvCleanupOwn`) what the server's stop
          -- needs of the construction
          srvStop.keep srv cfg E γrn γk ∗
          -- (the keep row, both arms; `DataDir.lean`) the generation's keeps for its next crash, at the run's own
          -- names: the snapshot directory's crash token (D-T7-2's, `specC`'s) and (B5 of notes/etcd-dist-d6.md) the
          -- WAL's and raft's durability keeps a first start allocates: T2's crash-aware invariant with its tokens
          -- (raft's crash token of the vacancy `NewServer` arms among them) and the stop's token (`srvDurKeep`),
          -- the WAL area's invariant with its crash token (`srvWalKeep`), and the durable spine `member/snap` (T8,
          -- D-T7-4); (D3-2, AR-1's C3; D3-3, AR-3's suggestion) at the run's WAL names and node
          -- (CS-8) the success arm's keep row `Ok` (today's: `srvKeepRow γ id cfg.DataDir' γrn`)
          Ok cfg γ id γrn) }}

/-- **Today's dist fresh arm**: `NewServer.specArmF_distK` with the keep rows in the triple: the WAL's fresh slot,
raft's durable state at `RaftState.init` with its vacancy and the snapshot map's authority before, the keep row
`srvKeepRow` after, nothing on error. -/
abbrev NewServer.specArmF_dist [π : Net.NetProtoGS] (on cmp : Bool) : Prop :=
  NewServer.specArmF_distK (GF := GF) (hG := hG) on cmp
    (fun cfg γ id _ γd => iprop(wal.bootRes cfg ∗ (raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit)))
    (fun cfg γ id γrn => srvKeepRow γ id cfg.DataDir' γrn)
    (fun _ _ _ => iprop(True))

/-- **The crash arm, on a member machine** (DRAFT): `NewServer.specC_dist`'s text (`NewServerCDist.lean`) at the
image's witnesses, with `NewServer.specArmC`'s edits of `specC` and only those: the loop in keep mode
(`srvBuiltRC .off … rnWalTokLK`), the keep row `srvKeepRow` on success, `specC_dist`'s two tokens moved into the error
arm. Its `Haufit` stays unconditional, as `specC_dist`'s and the k8s line's (KC-8 guarded `specG_dist` only); at
this arm's auth off the fresh arm's guard `on = true → authRecordsFit` would be vacuous, so factoring the two arms
into one text over `on` would drop it here: the plan's §4 open item. -/
abbrev NewServer.specArmC_distK [π : Net.NetProtoGS] (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64)
    (A : List EntryModel) (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec)
    (Pre : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → IProp GF)
    (Ok : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → RNNames GF → IProp GF)
    (Err : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    -- the raft network's names (#84 S4: the caller's, as `NewServer.specG_dist`'s)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  -- the restarted names the stopped ones where the cluster sees them
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  -- (auth-lease S4, 2026-11-16) a cluster outside raft's no-snapshot mode (`RestartNode`'s)
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain false false false →
  ρ.rd.kv.log0 = [[], []] →
  ρ.rd.kv.cmp = false →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' false ρ.rd.kv.cret →
  E₀.cmp = false →
  E₀.Nx = srvApi.kvNx ρ.rd false →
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
  raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  -- what the crash contract covers: no forced new cluster, the WAL in the data directory's
  -- dedicated WAL directory (wal-link P2)
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- `bootstrap`'s contract on a data directory a crash (or a stop) left
      "#HbootC" ∷ bootstrapCrashContract cfg U γ id N dir ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      -- the image the crash left, in the configuration's data directory (CS-8: the keep-dependent rows `Pre`;
      -- today's instance: the whole image `srvCrashImageAt γ ρo id cfg.DataDir' S σ i A D mb M`)
      "Himg" ∷ Pre cfg γ id ∗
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
      -- the cluster's KV invariant (the caller has it at `ρo`: `kvInv_restartNames`)
      "#Hkvinv" ∷ kvInvM false ρ.rd.raft ρ.rd.kv ∗
      -- (#84 S4, 2026-12-04) the network's HTTP side, as `NewServer.specGAtA`'s: the streams' registry and every
      -- other member's host registered with raft's protocol (`netHttpOk`; the start's `peerAddrG`, set once per address
      -- by `http.http_set_proto`), at names whose payload is the server's and directory `bootstrap`'s (until then the
      -- peer addresses' opaque `httpAddrAt γ pid a` and `noProxyEnv`, with `γn` the post's)
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Haufit" ∷ ⌜authRecordsFit⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      -- (the error arm) `specC_dist`'s keeps: raft's crash token of the vacancy `NewServer` arms and the snapshot
      -- directory's crash token (on success both are in the keep row)
      -- (CS-8) the error arm's keep row `Err`
      ((⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ Err cfg γ id) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data),
          -- (dist) the member's network names, with the in-process network's payload and directory;
          -- (R3-34 S2, 2026-11-29, `specC`'s) the restarted apply state and backend data: the image's, or,
          -- after the `.snap.db` recovery (a revived WAL snapshot above the image's index), the snapshot
          -- file's, a longer committed log
          ⌜envAgree E E₀ ∧ E.authOn = false ∧
            ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length))⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part's restart form, at the restart's apply state (the KV model of `A`)
          -- (keep mode) the restart's built part, the loop's WAL share without the stop's token
          srvBuiltRC .off srv γA ci TM E ρ ρ.rd
            (srvErM false ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk))
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N (rnWalTokLK γrn (srvRAddr srv)) ∗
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
            lease.srvInvAt false srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          srvStop.keep srv cfg E γrn γk ∗
          -- (the keep row, both arms; stronger than `specC_dist`'s post) (CS-8) the keep row `Ok`
          Ok cfg γ id γrn) }}

/-- **Today's dist crash arm**: `NewServer.specArmC_distK` with the keep rows in the triple: the whole crash image
before, the keep row `srvKeepRow` on success, raft's crash token of the vacancy and the snapshot directory's crash
token on error. -/
abbrev NewServer.specArmC_dist [π : Net.NetProtoGS] (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64)
    (A : List EntryModel) (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec) : Prop :=
  NewServer.specArmC_distK (GF := GF) (hG := hG) ρo S σ i A D mb M
    (fun cfg γ id => srvCrashImageAt γ ρo id cfg.DataDir' S σ i A D mb M)
    (fun cfg γ id γrn => srvKeepRow γ id cfg.DataDir' γrn)
    (fun cfg γ id => iprop((∃ x, nodeCrashTok γ.cl id x) ∗ srvSnapKeep γ id cfg.DataDir'))

/-- **The canonical `NewServer` spec on a member machine** (DRAFT, the restated `NewServer_dist` the plan proposes):
by the data directory's state, as `NewServer.specCanon`; the crash arm at auth off and no compaction. -/
abbrev NewServer.specCanon_dist [π : Net.NetProtoGS] (ds : DataDir) (on cmp : Bool) : Prop :=
  match ds with
  | .fresh => NewServer.specArmF_dist (GF := GF) (hG := hG) on cmp
  | .crash ρo S σ i A D mb M =>
      on = false → cmp = false → NewServer.specArmC_dist (GF := GF) (hG := hG) ρo S σ i A D mb M

/-! ## The crash-aware law (CS-8; P4-2's text, `notes/etcd-crash-t7.md` § "P4-2")

The keep-dependent rows of a run whose crash keeps live in the keep slot `srvKeepInv` (`SrvKeep.lean`), and the law
`NewServer.crashAware_dist.law`: the dist arms `specArmF_distK`/`specArmC_distK` at those rows. A `.law` (a `Prop`),
not an axiom: P4 takes it as a hypothesis; the crash-aware canonical proof (A) discharges it. -/

/-- **The fresh WAL area without its crash token and disk fragment** (`walAreaFresh`'s rows but `WalFs.walCrashTok`,
which a run over the keep slot finds in the slot's `srvWalKeep`, at the slot's `.first false false false`; B4 S4,
2026-12-04: and but `WalFs.walAbsent a.dir`, which the slot's `walNoSaveF` holds). -/
def walAreaFreshK (dir : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok)))

/-- **The WAL's fresh slot over the keep slot** (`wal.bootRes cfg`'s rows, `wal.bootRes_iff`, with the WAL area's
crash token in the keep slot: `walAreaFreshK`). -/
def wal.bootResK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ walAreaFreshK (srvWalDirOf cfg.DataDir') ∗
    dataAreaFresh cfg.DataDir')

/-- **The WAL's slot over the keep slot, with a first start's leftovers** (B4 S3, 2026-12-04;
`notes/etcd-crash-b4-trusted.md` §2.2): `wal.bootResLeftD cfg`'s rows in the keep slot's form, as `wal.bootResK` is
`wal.bootRes`'s: (A) the WAL area fresh (`walAreaFreshK`) and the data directory with leftovers from before
`wal.Create`, or (B) the WAL area holding `Create`'s blank WAL (`walAreaBlankK`) and the data directory with any
first start's leftovers; the area's crash token in the keep slot. `wal.bootResK` is an instance
(`wal.bootResK_bootResLeftK`). (B4 S10, 2026-12-04, `notes/etcd-crash-b4.md` §10.1) The data directory with half of
each claim on its names (`dataAreaLeftK`; was `dataAreaLeft`, the whole claims): the other halves are in the keep slot's
`.first false` row (`dataKeepF`), in a shape every crash keeps as a first start's leftovers. (B4 S17, 2026-12-04, WN-1
Q4) Or (C) the WAL area holding a blank WAL whose name may not be durable (`walAreaUnnamedK`) and the data directory
with leftovers from before `wal.Create`. -/
def wal.bootResLeftK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    ((walAreaFreshK (srvWalDirOf cfg.DataDir') ∗ dataAreaLeftK cfg.DataDir' false) ∨
     (walAreaBlankK (srvWalDirOf cfg.DataDir') ∗ dataAreaLeftK cfg.DataDir' true) ∨
     (walAreaUnnamedK (srvWalDirOf cfg.DataDir') ∗ dataAreaLeftK cfg.DataDir' false)))

/-- **A crash image over the keep slot**: `srvCrashImageAt`'s rows but the exclusive durable ones the slot holds
at `.restart false false` in its own form (raft's durable state `raftState … S` and the vacancy's crash token, until
`newRaftNode` moves them into `srvDurKeep`'s crash-aware invariant; the snapshot directory's `snapDirKeep`,
`srvSnapKeepK`), at the removal counter `γm` of the restart's key. -/
def srvCrashImageRest (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) (γm : GName) : IProp GF :=
  iprop(⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m ∗
    wal.crashImageR γ.cl S σ ∗
    (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
    (∃ Hs : WalHist, srvFilesCH dd id σ Hs D ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs) ∗
    (∃ (γd : GName) (c : Nat), ⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      -- (F1 option 2, 2026-12-04) the restart prefix's handle (`srvCrashImageAt`'s row; not the slot's)
      snapDirPre (config.snapDirOf dd) γd (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      monoNatAuthOwn γm 1 c))

/-- **The keep row's facts over the keep slot**: `srvKeepRow`'s pure facts tying the run's raft node names `γrn` to
the member, its pieces (`srvDurKeep`, `srvWalKeep`, the snapshot directory's keep, the spine) being in the slot. -/
def srvKeepRowF (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) : IProp GF :=
  iprop(∃ (cid : w64) (jd : Fs.Ino), ⌜γrn.node = γ ∧ γrn.id = id ∧
    γrn.wal.h.dir = srvWalDirOf dd ∧ γrn.wal.h.md = walMetaEnc id cid ∧ (dd, jd) ∈ γrn.wal.h.R ∧
    (γrn.wal.h.r, γrn.wal.h.jr) ∈ γrn.wal.h.R ∧ γrn.wal.h.r ≠ dd ∧ IsUnder γrn.wal.h.r γrn.wal.h.dir⌝)

/-- **The crash-aware `NewServer` law on a member machine** (CS-8; P4-2's text): at the generation `L`, the phase
variable `γph`, the slot's crash token's name `γt` (P4-4: the slot's crashed side), the slot's key `kr` and the backend's keeps `Kb`/`Kbc` (P4: `memberKbOf`/`memberKbcOf`), the dist
arm at the data directory's state `ds` with its keep-dependent rows in the slot `srvKeepInv`:
- fresh: before, the WAL's slot without the area's crash token, over a first start's leftovers (`wal.bootResLeftK`;
  B4 S3, 2026-12-04: until then the fresh areas, `wal.bootResK`), raft's vacancy without its crash
  token (`nodeVacantA`), the slot at the key `srvKeyF ρ` and half of its phase at `.first false false false`
  (whose content is raft's state at `RaftState.init` with the vacancy's crash token, the WAL area's keep and the
  snapshot map's authority);
- crash: before, the image without the slot's rows (`srvCrashImageRest`), raft's vacancy without its crash token
  (`nodeVacantA`, P4-6: the image's `nodeVacant` armed, as the fresh arm's), the slot at a restart key
  `srvKeyR ρo γm D` and the image's raft state `S`, and half of its phase at `.restart false false` (whose content
  is what the image gives directly: raft's state `S` with the vacancy's crash token and the snapshot directory's
  keep; P4-5/P4-6: raft's crash-aware durability, the WAL area's keep, the spine and the backend's keep move in
  only once `NewServer` opened the WAL, at `.restart true _`);
- both: on success, half of the phase at `.restart true true` and the keep row's facts (`srvKeepRowF`); on error,
  half of the phase at some phase.
Today's arms (`specArmF_dist`, `specArmC_dist`) are the same text at the rows in the triple.
(P4-3, 2026-12-02) The backend's keeps are parameters `KbL KbcL` (at the generation: `Kb := KbL L`), not universally
quantified: the callee fills the slot's `.first … true`/`.restart true` content with `Kb k`, so the law holds only at
keeps the backend's open can produce (at `Kb = False` it is false, P4-2's point); P4 takes it at `memberKbOf`/
`memberKbcOf`. -/
abbrev NewServer.crashAware_dist.law [π : Net.NetProtoGS] (ds : DataDir) (on cmp : Bool)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF),
  let Kb := KbL L; let Kbc := KbcL L
  match ds with
  | .fresh => NewServer.specArmF_distK (GF := GF) (hG := hG) on cmp
      (fun cfg γ id ρ γd => iprop(⌜kr = srvKeyF ρ⌝ ∗ wal.bootResLeftK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init Kb Kbc kr γph γt L ∗ srvKeepPh γph (1 : Qp).half (.first false false false)))
      (fun cfg γ id γrn => iprop(srvKeepPh γph (1 : Qp).half (.restart true true) ∗ srvKeepRowF γ id cfg.DataDir' γrn))
      (fun _ _ _ => iprop(∃ ph, srvKeepPh γph (1 : Qp).half ph))
  | .crash ρo S σ i A D mb M =>
      on = false → cmp = false → NewServer.specArmC_distK (GF := GF) (hG := hG) ρo S σ i A D mb M
        (fun cfg γ id => iprop(∃ (γm γd : GName),
          ⌜kr = srvKeyR ρo γm D ∧ γ.snapLoc id = some γd⌝ ∗
          srvCrashImageRest γ ρo id cfg.DataDir' S σ i A D mb M γm ∗ (∃ x, nodeVacantA γ.cl id x) ∗
          srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd S Kb Kbc kr γph γt L ∗ srvKeepPh γph (1 : Qp).half (.restart false false)))
        (fun cfg γ id γrn => iprop(srvKeepPh γph (1 : Qp).half (.restart true true) ∗ srvKeepRowF γ id cfg.DataDir' γrn))
        (fun _ _ _ => iprop(∃ ph, srvKeepPh γph (1 : Qp).half ph))

end spec

section corollaries
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode

/-- **The fresh areas are leftovers, over the keep slot** (B4 S3): `wal.bootResK cfg ⊢ wal.bootResLeftK cfg`. -/
theorem wal.bootResK_bootResLeftK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    wal.bootResK (GF := GF) cfg ⊢ wal.bootResLeftK cfg := by
  unfold wal.bootResK wal.bootResLeftK
  iintro ⟨%hw, Hw, Hd⟩
  isplitr
  · ipureintro; exact hw
  ileft
  iframe Hw
  iapply dataAreaLeft_K
  iapply dataAreaFresh_left $$ Hd

/-- **`specG_dist` is an instance of the dist fresh arm** (`NewServer.specCanon_GAtA`'s proof): the unconditional
`authRecordsFit` gives the guarded one; the stop's token split back out of the keep row (`srvKeepRow_stop`)
recombines the keep-mode built part into `srvBuiltG` (`srvBuiltGK_unkeep`); the rest of the keep is dropped. -/
theorem NewServer.specCanon_dist_G [π : Net.NetProtoGS] (on cmp : Bool)
    (h : NewServer.specCanon_dist (GF := GF) (hG := hG) .fresh on cmp) :
    NewServer.specG_dist (GF := GF) (hG := hG) on cmp := by
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γa γl H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded as Hpre
  iapply (h cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γa γl H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32) $$ [Hpre]
  · iNamed Hpre
    icases Hnboot with ⟨Hnb, Hrs, Hnv⟩
    iframe Hpkg Htok Hfg Hlcp Hboot Hzlg Hvoff Hcfgro Hrauth Hnb Hsrl Hidc Hpfxi Hidk HNZ0 Hpmint Hrdctx
    iframe Hids Hwtok Hkvs Hcok Hrev Hrd Hkvinv Hnet Hcci Hlslot Hγa
    isplitl [Hwdf Hrs Hnv Hsdir]
    · dsimp only
      isplitl [Hwdf]; · iexact Hwdf
      isplitl [Hrs Hnv]; · iframe Hrs Hnv
      iexact Hsdir
    iframe %Hγn
    iframe %Hsloc
    iframe %Hbuq
    iframe %Hdisk
    iframe %Hmmap
    ipureintro; exact fun _ => Haufit
  iintro !> %srv %err Hpost
  iapply HΦ
  icases Hpost with (⟨%Hl, Htok, -⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %Hq, Hss, Hwb, Hbg, Hgap,
    Hsb, Hsv, Hmc, Hrc, Hnm, Htt, Hlist, Hls, Httl, Hcf, #Hau, Hsk, Hkr⟩)
  · ileft; iframe Htok; ipureintro; exact Hl
  ihave ⟨Hst, -, -⟩ := srvKeepRow_stop (GF := GF) γ id cfg.DataDir' γrn $$ Hkr
  ihave Hbg := srvBuiltGK_unkeep (GF := GF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $$ [Hst Hbg]
  · iframe Hst Hbg
  iright
  iframe Htok
  isplitr; · ipureintro; exact He
  iexists γA, ci, TM, E, γrn, b, γk, τ
  isplitr; · ipureintro; exact Hq
  iframe Hss Hwb Hbg Hgap Hsb Hsv Hmc Hrc Hnm Htt Hlist Hls Httl Hcf Hau Hsk

/-- **`specC_dist` is an instance of the dist crash arm** (`NewServer.specCanon_C`'s proof), its keep weakened: raft's
crash token and the snapshot directory's come from the keep row on success (`srvKeepRow_stop`, with the stop's token
for `srvBuiltRK_unkeep`). -/
theorem NewServer.specCanon_dist_C [π : Net.NetProtoGS]
    (h : ∀ ρo S σ i A D mb M,
      NewServer.specCanon_dist (GF := GF) (hG := hG) (.crash ρo S σ i A D mb M) false false) :
    NewServer.specC_dist (GF := GF) (hG := hG) := by
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have h' := h ρo S σ i A D mb M rfl rfl cfg U γ id ρ E₀ N Φs γn dir m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded as Hpre
  iapply h' $$ [Hpre]
  · isplitr; · iassumption
    iexact Hpre
  iintro !> %srv %err Hpost
  iapply HΦ
  icases Hpost with (⟨%Hl, Htok, Hct, Hsk⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D',
    %Hq, Hss, Hwb, Hbr, Hsb, Hsv, Hmc, Hrc, Hnm, Htt, Hlist, Hls, Hcf, Hstk, Hkr⟩)
  · iframe Hct Hsk
    ileft
    iframe Htok
    ipureintro; exact Hl
  ihave ⟨Hst, Hct, Hsk⟩ := srvKeepRow_stop (GF := GF) γ id cfg.DataDir' γrn $$ Hkr
  ihave Hbr := srvBuiltRK_unkeep (GF := GF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $$ [Hst Hbr]
  · iframe Hst Hbr
  iframe Hct Hsk
  iright
  iframe Htok
  isplitr; · ipureintro; exact He
  iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D'
  isplitr; · ipureintro; exact Hq
  iframe Hss Hwb Hbr Hsb Hsv Hmc Hrc Hnm Htt Hlist Hls Hcf Hstk

end corollaries

end EtcdGrove
end Perennial

end

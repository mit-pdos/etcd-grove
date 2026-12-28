/-
`NewServer(cfg)` (`server.go`): the server's construction over `bootstrap`'s result. Lean-first
(no Rocq counterpart); the server-construction unit, stage N0 (2026-10-16; D13 and D13a-d:
`notes/decisions.md`, "The server's construction: `NewServer` over `bootstrap`'s result").

**The premises.**
* `bootstrap`'s contract (`bootstrapContract`, `InvBoot.lean`; D13b): a premise, not an axiom.
* `PreVote` (etcd's embed sets it by default) and `CheckQuorum` (which etcd always sets) either
  way since 2026-10-17 (D15's patched fork, which turned `CheckQuorum` off, reverted; until then
  `cfg.PreVote` had to be unset).
* The cluster's ghost state, as `NodeStartSpec`'s: raft's names `γ` with this node's ghost state
  at the bootstrap log's state, the committed bootstrap log, raft's commit invariant, the budget;
  and the outputs of `allocClientBoot`'s continuation for this server (the fresh-token
  authorities and, since D19g (a), 2026-10-18, the KV invariant `kvInvOff` at the bootstrap log, which
  holds the client's half of the committed log and gives raft its standing update `noopAu`:
  until then `NewServer` took `rLog γ bootLog` and allocated `kvInvOff` itself, which no caller of
  raft's allocation could meet) and raft's read credits (`ownRaftGhost_alloc_boot`; all of it
  `srvRaftBoot_alloc`, `NewServerAlloc.lean`). **Since stage M4 of D21 (2026-10-19) the cluster's
  resources are allocated once for the cluster and the member takes its share**
  (`srvClusterBoot_alloc`, `srvMemberBoot_alloc`): the claims of request ids (`idClusterInv`, one
  map for the cluster keyed by the full id, D21e (A), with the claimers' facts `Φs` per prefix, the
  server's at its own; the reserved id `0`, `idNoZero`), the proposals' mint (`srvPropMint`) and
  the read contexts (`srvRdCtxInv`), persistent; and the member's prefix's entry with its slots
  (`idShare`) and `2 ^ 48` of raft's read credits. Until then `NewServer` took the fresh-token
  authorities, raft's whole read budget and fresh generator names, and required the member id's 16
  low bits not `0` (now the allocation's pure premise, with the prefixes distinct).
* **The names chosen before the call** (D13a): the request path's names `ρ` (the read names at the cluster's raft names, the start log empty and the start index `0`,
  fresh, but the KV state's variable, `srvReadNamesFreshNK`), the store's index names and certificate map and the revisions' map (fresh), which the
  stand-in environment `E₀` carries (the construction's apply environment agrees with it,
  `envAgree`).
* The start `bootKV` at the consistent index `0` (the workload clause `clusterWorkloadOk`, a
  premise until D19c, D13c, is proved, `clusterWorkloadOk_of`; its residual size bound
  `clusterLogBound`, a premise until D19c's move, 2026-10-18, is gone: the apply thread checks the
  size clauses at the log it meets, small by the store's time receipts); the member id's 16 low
  bits not `0` (since M4 the cluster's allocation's premise) and the conf-change policy
  `srvCCPolicy` admitting id-`0` conf changes only (D19c: no request claims the id `0` of raft's
  bootstrap conf changes); the lifetime bounds (D14g, D17, D19b): the logic's thread bound
  `threadBound GF ≤ backend.rdPoolN`, `2 ^ 28` (J8a-6, 2026-11-01: the transport's thread pool;
  `2 ^ 31` until then; the backend-auth-split stage, 2026-11-02: also the backend's pool of readers),
  and the time-receipt bounds `receiptBound GF ≤ 2 ^ 48` (D19b: the id generator's invariant holds
  a receipt per id issued, so fewer than `2 ^ 48` ids; until then the premise `idLifeBound`) and
  `receiptBound GF ≤ N + 1` (D19b: the `N` write tokens go in a receipt-backed budget (made by
  `start` until M2's item 15, stage B3, now by `NewServer`; in compaction mode also the compaction's supply),
  one taken per applied entry; until then the premise `srvLifeBound`, at most `N` entries); the
  first also bounds the store's sealed logs (`storeSmall_of_receipts`: mvcc's index writer holds
  a receipt per change; until D19b the premise `storeSmall`) and, given to the store
  (`mvcc.NewStore`'s premise, D19c's move), a write transaction's changes and the log the apply
  thread meets (until then the premise `clusterLogBound`); with the bootstrap log (the initial
  peers) shorter than `2 ^ 60` (D19b stage 5) it also bounds every index raft's `Ready`s hand out
  below `MemoryStorage.Append`'s `2 ^ 61` (until then the premise `rnLogFits`, an Iris statement
  on every `Ready`).
* `NodeStartSpec`'s trust-boundary premises (the raft wrapper's contracts; since 2026-11-03 not
  `rnTickerOk`, since proved where the ticker is made: Perennial's `time` specs are
  `newRaftNode.wp_proof`'s callees; `Stop` of a started node, `rnStopOkStarted`, D19r (A):
  until then of every location, false of Go), the configuration's logger and feature gate (a
  `*featuregate.featureGate`, for `addFeatureGateMetrics`'s type assertion), the packages' init
  facts `start` needs (`context`'s `closedchan`; since D19r (C), (D) the raft status's mutex and
  `pkg/wait`'s `closec` come from `etcdserver`'s and `pkg/wait`'s facts).
* (D19r (B), (F), 2026-10-18) what `bootstrap` takes: the configuration's URLs read-only
  (`bootCfgRO cfg U`) and the storage registry's authority, empty (`memStorRegAuth ∅`), which the
  caller allocates; `bootstrap`'s new `MemoryStorage` joins it.
* (D21 M2, 2026-10-19) **the raft network** (`rafthttp/Net.lean`): a network whose payload is the
  server's messages' bundle (`srvNet`) and whose URL directory is `bootstrap`'s (`dir`: the
  members' records name their own URLs), which `rafthttp.Transport.Start` takes with the server's
  inbound methods (`srv_netRaftOk`: `Process`, `IsIDRemoved`, the two reports). (2026-10-24,
  rafthttp stage 6d) The network's HTTP side ready (`netHttpOk`: every other member's hosts
  registered with the raft protocol) and its directory well formed (`netDirOk`); each peer `AddPeer` adds
  borrows eight of `lgMu`'s reader slots, each request the member's raft handler serves one (with
  one of the transport's reader tokens), `httpProcSlots` of them. (Until stage 6d the member's
  slot `netSlot γn id`, and `2 ^ 29` of `lgMu`'s reader slots for the transport's axiom; until D21
  M2 the named premise `transportEffectsOk`, opaque.)

* (D22 S-j2, 2026-10-20; approved by the user, `notes/decisions.md`, "D22's environment assumptions
  approved") `storage.dbOpensOk`: bbolt's `Open` succeeds on the files the server opens after its
  start, which the snapshot path's `OpenBackend` needs; and, in `bootstrap`'s contract (`bootOk`'s
  `Hpath`), the backend file's directory entry, which `NewServer` returns for that path.
  (2026-10-31, the user's decision: `notes/decisions.md`, "The WAL's readiness and one disk
  premise") Widened to `storage.diskOk`, the one disk premise: with `dbOpensOk`, the snapshot's
  files and the storage's releases (`snapOpensOk`) and the WAL's snapshot records and close
  (`walSaveOk`, `walCloseOk`); and `bootOk` gives the WAL's open token (`storage.walOpen`).

**The postcondition** (D13d): an error, the server `nil`; or the built part `srvBuiltG`
(`InvBuild.lean`; `srvBuilt` at `on = false`) at the server's raft environment `srvErM ρ E₀ …`,
for an apply environment `E` agreeing with `E₀`, its auth the mode's (the client's `etcdKV` at the bootstrap log's model comes from
the allocation since D19g (a)). The
row of `isServerBuilt` the built part leaves out, `run`'s snapshot contract `rnSnapOnce`
(`srvBuildGap`, `isServerBuilt_of_gap`, `BuildGap.lean`), is given too since D17d (2026-10-18):
`bootOk` hands the fresh `MemoryStorage`'s application snapshot token, which raft's `StartNode`
lends `InitialState` and gives back, and `MemoryStorage.Snapshot`'s application triple reads
(`rnSnapOnce_of_tok`); until then it was the residual premise of whoever composed `NewServer`
with `start`. The watch store
(`srvWatchBuilt`, 2026-10-18): the server's `kv` the watchable store, with the watch-token pool
allocated from `mvcc.New`'s tokens (`mvcc.watchTokPool_alloc`, under the time-receipt bound).
(D21 M5, 2026-10-19) The server's membership in the network (`srvNetMember γn srv id τ`: what its
inbound path reads and its transport `τ`, frozen, every other member added as a peer), which
`RaftHandler` takes to give the member's raft handler, for serving it on the member's peer URL;
(2026-10-24, rafthttp stage 6d) one of the transport's reader tokens (`srvTrTok`, for
`CutPeer`/`MendPeer`) and `httpProcSlots` copies of what each request the handler serves borrows
(`srvServeRes`, for `http.Serve`). The raft loop's key to the transport's `Send` (`srvTrKey`,
`srvEr`'s `S`) is in the built part.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootContractMode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWatchBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.BootCfg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorRecover
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorSlot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokIssuer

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

/-- **`NewServer(cfg)`** (see the file header), the server at auth on (no-mode N3 m5a, 2026-12-06: until then in
the auth mode `on`, a parameter; every server now runs the auth applier, and the lease premise is keyed on
the deployment's auth setting `ρ.rd.kv.au`):
the one written-out triple (step 6 of `notes/spec-first-plan.md`'s hubs, 2026-11-03: until then
`NewServer.spec` and `NewServer.specM` were full copies of it at fixed modes, each about 200 lines,
and every change to the construction was made three times; they are its instances below). The
compactor by its slot (`v3compactor.bootCfg`: off, or on in revision or periodic mode; the KV admits compaction
requests in either auth mode, since the `cmp` removal's Stages B and B′). With auth on, the simple token provider (and,
auth-lease S3c, 2026-11-15, in a granting cluster no lease expiring; until then no lease granted); the KV invariant, the raft environment and the built part are the mode's (`kvInv`,
`srvErM`, `srvBuiltG`, `ServerOn.lean`; at `on = false` today's: `kvInvM_false`, ...). With auth
on, the proof (`NewServer.wp_proofG`) takes the auth store's construction as the contract
`authSrvTP true` (`AuthSrv.lean`). -/
abbrev NewServer.specG : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    -- (D21 M2, 2026-10-19) the raft network and its URL directory
    (γn : NetNames GF) (dir : w64 → List GoString)
    -- (2026-10-26, D22 J2, R-loc) the member's snapshot directory's names (`SrvRaft.snapLoc`;
    -- raft's `RaftNames.reSnapLoc` until 2026-10-27)
    (γd : GName)
    -- (2026-11-04, the lease-expiry plan's Part C) the cluster's lease mode, the caller's choice
    (m : lease.Mode),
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
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
  ρ.rd.kv.log0 = [[], []] →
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
  -- the auto-compactor's configuration against the cluster's retention (the compactor's slot,
  -- `v3compactor.bootCfg`: off, or on in revision or periodic mode; K1 of `notes/k8s-compactor-plan.md`,
  -- 2026-11-04, the user's approval; until the `cmp` removal, on only in compaction mode)
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
  -- (R8, 2026-11-07) the stand-in's KV witness the server's at the read names (`srvKVInvsU`'s
  -- `E.Nx = kvNxM ρ.rd`, `srvApi.kvNx` per mode, which `envAgree`'s `E.Nx = E₀.Nx` reads off the post)
  E₀.Nx = srvApi.kvNx ρ.rd →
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
  -- the transport's `X-PeerURLs`)
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  -- (2026-11-03, the final whole-`bootOk` review's S2 and M2; slots of the slot convention,
  -- `notes/spec-first-plan.md`) the raft node's condition on the configuration (a positive
  -- heartbeat, a scope restriction: `raftNode.bootCfg`), and the transport's on its directory, of
  -- raft's peers (the members it names exactly raft's, at most `peersMax`: `rafthttp.bootCfg`, a
  -- coupling the transport owns)
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  -- (the auth plan's E2i) with auth on, the simple token provider with a positive TTL that fits
  -- `time.Duration(cfg.TokenTTL) * time.Second`
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  -- (2026-11-04, the lease-expiry plan's Part C; the slot convention) the lease subsystem's boot
  -- premise at the mode `m` (`lease.bootCfg`, `LeaseApi.lean`): the KV names' grant flag the mode's,
  -- in a granting cluster no lease expiring, in either auth mode (auth-lease S3c, 2026-11-15: until
  -- then with auth on no lease granted, lease-grant 2.13) (and
  -- until the lease-expiry plan's S2–S4, 2026-11-05, the open cases, `srvGrantOpen`; lease-grant
  -- D2); until 2026-11-12 also the lessor's checkpointer's effects (the opaque `ckptEffectsOk`,
  -- `NewLessor`'s premise; D14e, unit N4), deleted: no checkpointer is installed (`Hlcp`), so it
  -- covered no call
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au →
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
      "#Hboot" ∷ bootstrapContractFAt true iprop(emp) cfg U γ id ctxs N dir ∗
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
      "Hwdf" ∷ wal.bootRes cfg ∗
      -- the cluster's (the node API's allocation, 2026-10-27): this node's boot token, of the
      -- peers `γ.vs` with the contexts `ctxs`, with (2026-11-01, durability layer 4) its durable
      -- state at `RaftState.init` and its vacant id (`StartNode`'s), and the server's raft invariant
      "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
        nodeVacant γ.cl id) ∗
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
      -- (pg11, S6-b option (1), 2026-12-10) in a revocable deployment, the member id's right to register
      -- as the claims' spender (`spRight`, exclusive per id, minted once by the cluster allocation)
      "Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
      -- the names chosen before the call (D13a), fresh
      -- (strict M1, 2026-11-06, the draft's `newServerStoreFreshA`) the server's names of the
      -- store's state fresh (until then mvcc's `idxFresh E₀.γ.idx`), and the KV certificates' map
      -- the read names' (until then the store's, `ρ.rd.kv.cok = E₀.γ.cok`)
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      -- the KV invariant at the bootstrap log (D19g (a): allocated with raft's ghost state,
      -- whose standing update `noopAu` it gives, `srvRaftBoot_alloc`)
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      -- (D21 M2, 2026-10-19) the raft network, whose payload is the server's (`srvNet`) and
      -- directory `bootstrap`'s (until then the named premise `transportEffectsOk`); (2026-10-24,
      -- rafthttp stage 6d) its HTTP side ready (until then the member's slot, `netSlot γn id`)
      -- (lease 7(b) Phase B, 2026-12-11) every listed peer URL answering the raft protocol (`peerAddrsOk`;
      -- `rafthttp.memberNet`'s), for the request path's `srvPeersOk`
      "#Hpao" ∷ peerAddrsOk γn ∗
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
      "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗ "Hsdir" ∷ ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗
      -- the named premises of the constructors' axioms (D14e, unit N4): the auth store's record
      -- bound (until 2026-11-12 also the lessor's checkpointer's effects, through `lease.bootCfg`)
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
      -- `NodeStartSpec`'s trust-boundary premises
      -- (wal-nostorageok, 2026-11-21: `rnNewStorageOk` gone, proved: `rnNewStorageOk.law`)
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      -- the packages' init facts `start` needs
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF),
          -- (the auth plan's E3zb, 2026-10-28) with auth on, the mode `.on γa` (`Start.spec`'s at `.on γa`)
          ⌜envAgree E E₀ ∧ ∃ γa, E.authMode = .on γa⌝ ∗
          -- (per-type stage B2, 2026-11-11, r5 §4.2) the raw serving stocks: the revocation's built
          -- part, the gRPC run pool's store tokens with `bemu` slots
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- (D22 J1b, 2026-11-01, the user's decision) the KV's closer and the backend file's
          -- directory entry are in the built part (`srvSnapBoot`'s `srvSnapRes`)
          srvBuiltG srv γA ci TM E ρ ρ.rd (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
            γrn b (W64 0)
            (W64 0) bootKVOn N ∗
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
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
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
          lease.srvInv srv E m ∗
          -- (2026-11-05, the lease-expiry plan's E3 (c) stage 2) the lease-TTL row's raft part at
          -- the peers (`leaseTTLRowR`, `LeaseRead.lean`): the member id, the node `StartNode` made
          -- (a first start), every committed configuration the boot's
          leaseTTLRowR srv γ.vs ∗
          -- (authkv's Main, 2026-10-30) the TLS fallback's configuration field, the
          -- configuration's (`srvTLSId_false` refutes the fallback when it is `false`), and with
          -- auth on the auth store's cost field (`BcryptCost()`'s) and (C1's A4, 2026-10-31) its
          -- `Authenticate` side at the server's reader resource (`srvAuthStoreOn`)
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗ srvRootAuthAt srv E.authMode ∗
          -- (the restart plan's R2b-3d; 2026-11-05, the stop's slot, `StopApi.lean`: until then
          -- inline, `srvStopKeep`, `srvTrKeyOf`, the auth-off `srvCleanupOwn`) what the server's stop
          -- needs of the construction
          srvStop.keep srv cfg E γrn γk }}

/-- **`NewServer(cfg)` with the lessor at the caller's name `γl`** (F7 step 2, 2026-11-26; F2's P-L1 carried into
the in-process spec): `NewServer.specG` (its comments there) with the binder `γl`, the premise `"Hlslot"` (half of
`γl`'s lessor map authority at `∅` and the start's slot `lease.lessorSlot γl`, what `lease.NewLessor.specAt`
takes), first in the precondition, and in the post `mvcc.api.mvccLeases E.γ = γl`. `NewServer.wp_proofGAt`
proves it; `NewServer.wp_proofG` derives `specG` from it by allocating the slot (`lease.lessorSlot_alloc`). -/
abbrev NewServer.specGAt : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString)
    (γd : GName)
    (m : lease.Mode)
    -- (F7 step 2) the member's lessor name, the caller's
    (γl : GName),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  γ.rule = srvRule (W64 0) γ.boot →
  (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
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
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au →
  bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
      "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      "#Hboot" ∷ bootstrapContractFAt true iprop(emp) cfg U γ id ctxs N dir ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      "Hwdf" ∷ wal.bootRes cfg ∗
      "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
        nodeVacant γ.cl id) ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      -- (pg11, S6-b option (1), 2026-12-10) in a revocable deployment, the member id's right to register
      -- as the claims' spender (`spRight`, exclusive per id, minted once by the cluster allocation)
      "Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      -- (lease 7(b) Phase B, 2026-12-11) every listed peer URL answering the raft protocol (`peerAddrsOk`;
      -- `rafthttp.memberNet`'s), for the request path's `srvPeersOk`
      "#Hpao" ∷ peerAddrsOk γn ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗ "Hsdir" ∷ ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF),
          ⌜envAgree E E₀ ∧ (∃ γa, E.authMode = .on γa) ∧
            mvcc.api.mvccLeases E.γ = γl⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          srvBuiltG srv γA ci TM E ρ ρ.rd (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
            γrn b (W64 0)
            (W64 0) bootKVOn N ∗
          srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
          lease.srvInv srv E m ∗
          leaseTTLRowR srv γ.vs ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗ srvRootAuthAt srv E.authMode ∗
          srvStop.keep srv cfg E γrn γk }}

/-- **`NewServer(cfg)` with the lessor and the auth names at the caller's** (#50 F7 S2, P-A1, 2026-11-26; as F2's P-L1
for the lessor): `NewServer.specGAt` with the binder `γa`, the premise `"Hγa"` (with auth on, `srvAuthNamesFresh γa`:
the auth names' fresh authorities, which `NewServer` allocated until then: the token provider's, the auth store's
boot ones and the readiness cell), first in the precondition, and in the post the mode `.on γa` in place of
`∃ γa`. The in-process form of `etcd_dist.NewServer.specG_dist` (whose `authNamesFreshD γa` is
`srvAuthNamesFresh γa`, `etcd_dist.authNamesFreshD_iff_srv`). `NewServer.wp_proofGAtA` proves it;
`NewServer.wp_proofGAt` derives `specGAt` from it (`srvAuthNamesFresh_alloc`). (2026-11-27, restartN's first
boots) With a frame `R` that `bootstrap`'s contract borrows for the call (`bootstrapContractF R`, in place of
`bootstrapContract`): the caller gives `R` and gets it back in the post, on every path; `specGAt` is the case
`R = emp`. (discovery, 2026-12-28) At any start condition `Fr`
(`BootStart`): `bootCfgFresh`, or `bootCfgNew` when the members come from the discovery service. -/
abbrev NewServer.specGAtA (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString)
    (γd : GName)
    (m : lease.Mode)
    -- (F7 step 2) the member's lessor name, the caller's
    (γl : GName)
    -- (#50 F7 S2, P-A1) the member's auth names, the caller's
    (γa : auth.AuthNames)
    -- (2026-11-27, restartN's first boots) the frame `bootstrap`'s contract borrows (`bootstrapContractF`)
    (R : IProp GF),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  γ.rule = srvRule (W64 0) γ.boot →
  (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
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
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au →
  bootCfgOk cfg → Fr cfg U → N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ -- (#50 F7 S2, P-A1; no-mode N3 m5a: every server) `γa`'s fresh authorities (`srvAuthNamesFresh`)
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
      "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- (#34, 2026-12-28) `bootstrap`'s contract at the one read mode the server uses (2026-12-27: with auth on too)
      "#Hboot" ∷ bootstrapContractFAt true R cfg U γ id ctxs N dir Fr ∗ "HR" ∷ R ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      "Hwdf" ∷ wal.bootRes cfg ∗
      "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
        nodeVacant γ.cl id) ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      -- (pg11, S6-b option (1), 2026-12-10) in a revocable deployment, the member id's right to register
      -- as the claims' spender (`spRight`, exclusive per id, minted once by the cluster allocation)
      "Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      -- (lease 7(b) Phase B, 2026-12-11) every listed peer URL answering the raft protocol (`peerAddrsOk`;
      -- `rafthttp.memberNet`'s), for the request path's `srvPeersOk`
      "#Hpao" ∷ peerAddrsOk γn ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗ "Hsdir" ∷ ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            mvcc.api.mvccLeases E.γ = γl⌝ ∗
          -- (etcd-grove#98 Serve_dist P1, 2026-12-19) the token registry of the member's raft log at `γa`'s token
          -- map (`tokRegistry`, persistent: every token the simple provider issued is backed by a committed
          -- Authenticate entry or is an internal root token), allocated with the provider (`srvTokRights_install`)
          tokRegistry ρ.rd.raft γa.tok ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          srvBuiltG srv γA ci TM E ρ ρ.rd (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
            γrn b (W64 0)
            (W64 0) bootKVOn N ∗
          srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
          lease.srvInv srv E m ∗
          leaseTTLRowR srv γ.vs ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗ srvRootAuthAt srv E.authMode ∗
          srvStop.keep srv cfg E γrn γk) }}

/-- **`NewServer(cfg)`, one case of the one triple** (one-spec M2, 2026-12-06; drafted as `NewServer.specOne`,
M0): for the custody `κ` and the data directory's state `ds` (§1.1), in the
deployments `srvModeOk` admits (no-mode N3 m5a: keyed on the KV names; until then an auth mode `on`). The precondition: the environment, the
configuration, the bootstrap contract (until M2), the thread token, the data directory, raft's log invariant, the
request ids, the KV state, the lessor's and the auth names, the network and its lent frame `R`. On success: the built
part at the start point `dsStart ds A' D'` with the loop in `κ`'s keep mode, the served rows, the network, the lease
subsystem, the stop's keep and the directory's keep row `srvDirRun κ`; on error, `srvDirErr κ`. `Fr` is the start condition of the configuration and of `bootstrap`'s first-start contract
(`bootCfgNew` when the members may be discovered, `bootSrc` then in `R`). -/
abbrev NewServer.specCase (κ : SrvCustody GF) (ds : DirState)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (N : Nat) (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode) (γl : GName)
    (γa : auth.AuthNames) (R : IProp GF),
  srvModeOk ds ρ.rd.kv →
  {{ "#Henv" ∷ MemberDir.envOk ∗
     "#Hcfg" ∷ MemberDir.cfgOk cfg U γ id dir ρ m N Fr ∗
     "#Hboot" ∷ MemberDir.bootContract κ R cfg U γ id N dir ds Fr ∗
     "Htok" ∷ threadTok ∗
     "Hdir" ∷ srvMemberDir κ γ ρ id cfg.DataDir' ds ∗
     "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
     "Hids" ∷ srvReqIds ρ E₀ id ∗
     "Hkv" ∷ MemberDir.kvMember ρ E₀ ∗
     "Hlease" ∷ lease.lessorFresh γl ∗
     "Hauth" ∷ auth.namesFresh γa ∗
     "Hnet" ∷ rafthttp.memberNet γn (srvNet γ) γ.vs id dir ∗ "HR" ∷ R }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ srvDirErr κ) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γrn : RNNames GF)
          (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64) (A' : List EntryModel) (D' : backend.Data)
          (k0 : Nat),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧ dsStart ds A' D'⌝ ∗
          MemberDir.srvBuiltS γa srv γA ci TM E ρ k0 E₀ id γn γk γrn b at₀ A' N
            (rnWalTokLM κ.keeps γrn (srvRAddr srv)) ∗
          MemberDir.srvServed srv E cfg dir ∗
          MemberDir.netUp γn srv id τ ∗
          MemberDir.srvLeaseRun srv E m γ.vs ds D' ∗
          srvStop.keep srv cfg E γrn γk ∗
          srvDirRun κ ds γ id cfg.DataDir' γrn) }}

/-- **`NewServer(cfg)`** (the one-spec plan, `notes/etcd-one-spec-plan.md` §1): for every custody `κ`, data
directory state `ds`, the case `NewServer.specCase κ ds` (`NewServer.wp_proof`, by
cases: `(solo, fresh)` and `(solo, stopped)` proved, the others its gated law `NewServer.arm.law`). -/
abbrev NewServer.spec : Prop :=
  ∀ (κ : SrvCustody GF) (ds : DirState), NewServer.specCase (GF := GF) (hG := hG) κ ds

end spec

end EtcdGrove
end Perennial

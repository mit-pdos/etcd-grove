/- Lean-first (no Rocq counterpart).

`etcdserver.NewServer(cfg)` on a member machine of a distributed deployment: `NewServer.specGAtA` (the in-process
spec with the caller's lessor and auth names) at the frame `emp`, with the member's auth names' fresh authorities
written `authNamesFreshD`. Proved: `NewServer_dist.wp_proof` (`Proof/.../etcd/dist/NewServerDist.lean`) is a theorem
from `NewServer.specGAtA` (#84 S4, 2026-12-04; until then an interim axiom, `notes/etcd-dist-plan.md`, "Interim
transport").

**What differs from `NewServer.specGAtA`** (`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`; the order of
the binders `γa γl` and of the precondition's conjuncts aside):
* the binder `[π : Net.NetProtoGS]` (the net extension's protocol ghost state; unused since #84 S4);
* no frame `R` (`specGAtA` at `R = emp`), and `bootstrapContract` in place of `bootstrapContractF emp`;
* `authNamesFreshD γa` in place of `srvAuthNamesFresh γa` (`etcd_dist.authNamesFreshD_iff_srv`).
(#84 S4, 2026-12-04) The network is the in-process spec's: the network's names `γn` a binder, its HTTP side
`netHttpOk γn id` with `γn.N = srvNet γ` and `γn.dir = dir`, which a member builds from the start's peer address facts
(`etcd_dist.netHttpOk_of_facts`: every peer address set once to `raftProto (netRh γn)` by `http.http_set_proto`).
Until then the precondition had, in their place, every other peer's address set to the opaque `httpPeerSvc γ.cl pid`
(`httpAddrAt`) and `noProxyEnv`, and the post `∃ γn` (`etc/dist-axiom-diff.py` checked that list; its pair is retired with the axiom).
History of the other differences, which `specGAtA` has since taken:
* (F7, P-A1, 2026-11-26) the member's auth names `γa` are the caller's (the start's per-member allocation,
  `DistView.au mid`): the binder `γa`, the premise `"Hγa"` (with auth on, `authNamesFreshD γa`: the fresh
  authorities `NewServer` allocates in one process, `auth.authBoot_alloc`, `tokAlloc`, `srvTpInv_alloc`), and in the
  post `E.authMode = .on γa` with auth on, in place of `∃ γa`;
* (F2, P-L1, 2026-11-26) the member's lessor name `γl` is the caller's (`DistView.ls mid`): the binder `γl`, the
  premise `"Hlslot"` (half of `γl`'s ghost map authority at `∅` and the start's slot `lease.lessorSlot γl` holding
  the other half), and in the post `mvcc.api.mvccLeases E.γ = γl`. These are token-identical to the in-process
  `NewServer.specGAt`'s (F7 step 2; there `Hlslot` is first in the precondition, here last), which
  `NewServer.wp_proofGAt` proves: `lease.newLessor_alloc_at` opens the slot, takes the other half, and closes it with
  the lessor's history law `lessorHistOk γl` and a pin.
The construction does not depend on the ghost names. With a distinct `γa` and `γl` per member (the start's,
`ClusterNames.NamesInj`), the start meets `Serve_dist.spec`'s `memberUpOnL`/`memberUpL` and the lessor axioms'
premise `∀ a b, Γ.ls a = Γ.ls b → a = b`. (Until 2026-11-26 `γa` was the post's and the lessor name `NewServer`'s
own, and the `etcdURLsFit` premises were dropped: `notes/axiom-review/f7-diff-vs-inprocess.md`.)
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootAuth

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewServer(cfg)` on a member machine** (see the file header), for the deployment's auth
setting `on` (no-mode N3 m5a: `ρ.rd.kv.au = on`; the member is built at `.on γa` either way). -/
abbrev NewServer.specG_dist [π : Net.NetProtoGS] (on : Bool) : Prop :=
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
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
  ρ.rd.kv.au = on →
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
  -- the auto-compactor's configuration against the KV's compaction mode and the cluster's retention
  -- (the compactor's slot, `v3compactor.bootCfg`: off in either mode, or on in compaction mode in
  -- revision or periodic mode; K1 of `notes/k8s-compactor-plan.md`, 2026-11-04, the user's approval;
  -- until then inline, the compactor on exactly in compaction mode)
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
  -- the transport's `X-PeerURLs`); (M1 and F7, 2026-11-26) restored here: this statement was copied from
  -- `specG` before `specG` took the premise (`notes/axiom-review/dist-axiom-diff.md`, `f7-diff-vs-inprocess.md`)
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
      -- (#84 S4, 2026-12-04) the network's HTTP side, as `NewServer.specGAtA`'s: the streams' registry and every
      -- other member's host registered with raft's protocol (`netHttpOk`; the start's `peerAddrG`, set once per address
      -- by `http.http_set_proto`), at names whose payload is the server's and directory `bootstrap`'s (until then the
      -- peer addresses' opaque `httpAddrAt γ pid a` and `noProxyEnv`, with `γn` the post's)
      -- (lease 7(b) Phase B, 2026-12-11) every listed peer URL answering the raft protocol (`peerAddrsOk`;
      -- `rafthttp.memberNet`'s), for the request path's `srvPeersOk`
      "#Hpao" ∷ peerAddrsOk γn ∗
      "#Hcodec" ∷ encoding.json.codecDirect ∗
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
      -- (F7, P-A1, 2026-11-26) `γa`'s fresh authorities, the caller's (no-mode N3 m5a: with auth on or off)
      "Hγa" ∷ authNamesFreshD γa }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF),
          -- (the auth plan's E3zb, 2026-10-28; no-mode N3 m5a: with auth on or off) the mode `.on γa` (`Start.spec`'s at `.on γa`;
          -- F7, P-A1: at the caller's `γa`)
          -- (dist) the member's network names, with the in-process network's payload and directory
          -- (F2, P-L1) the member's lessor at the start's name
          ⌜envAgree E E₀ ∧ ρ.rd.kv.au = on ∧ E.authMode = .on γa ∧
            mvcc.api.mvccLeases E.γ = γl⌝ ∗
          -- (etcd-grove#98 Serve_dist P1, 2026-12-19) the token registry of the member's raft log at `γa`'s token map
          -- (`NewServer.specGAtA`'s): every token the simple provider issued is backed by a committed Authenticate entry
          -- or is an internal root token; `etcdstart.memberUpOnL` carries it to `Serve_dist`
          tokRegistry ρ.rd.raft γa.tok ∗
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

end spec

end EtcdGrove
end Perennial

end

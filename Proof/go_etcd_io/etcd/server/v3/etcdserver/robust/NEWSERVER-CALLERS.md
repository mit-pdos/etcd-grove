# NewServer caller checklist (M5 exit: one canonical spec)

Worktree `/shared/etcd-grove-wt/robust-scaffold` at `2fca7d3a12`, read-only (no builds, no edits). Author: H7 helper f2n7, 2026-12-09.

Target: `NewServer.spec` (`∀ κ ds, NewServer.specCase κ ds`, Spec `NewServer.lean:646`) is the one spec, and
`NewServer.specCaseComp` (`RestartComp.lean:258`, DRAFT) is its case form. Every other form is deleted or a derived corollary.

Method: a comment- and string-stripping scan of every `.lean` file (scratchpad `ns/scan.py`) for the form names,
their `wp_proof*` theorems, their `wp_NewServer*` links, `NewServer.arm.law` and `NewServer_dist.wp_proof`; tiers by
`python3 etc/tier-check.py --tier MODULE`; reach by import cones (A = `crash/EtcdBootCOff` (theorem A,
`etcdBootCOff_holds`), C = `crash/ClusterStartCC` (`clusterStartDCC`), TLR = cone of a `TopLevelRobustness` module).
A "reaches" column says the module is in that cone. It is not the same as the statement naming a form; where the
statement names one, the notes say so.

## Counts

**26 files use the forms in Lean code** (4 Spec definers, 7 server-internal proof/linking files, 13 caller files,
the etcdstart `Link`, 1 SpecPlan file). Also 1 Link list (`etc/link-lean-first-common.txt`: 4 `etcdserver_NewServer+*`
entries and 4 `etcdstart_newServerMode*` entries over them). That is 25 Lean files without SpecPlan, close to E's ~25.

The lead's grep gave 78 files. The other 52:
- **other `NewServer`s (13 files):** grpc's and grpc/health's `NewServer.spec` (Spec/Proof `google_golang_org`,
  v3rpc `Link`/`Server`, grpcdriver `Link`/`Server`, QuePaxa), the k8s daemonset apimodel's `NewServer`, `Net`'s
  `net/rpc` `NewServer`, and Gryff/Hraft/Epaxos/SwiftPaxos `wp_NewServer`;
- **comment-only (~39 files):** DeploymentDefs, MemberLessor, MemberNames, ServeOffWatchBound, MemberGen,
  NewServerFacade, BootDist, etcdstart Defs/Restart/StartStop, the etcdstart Spec files (BuildServer, StartMemberAuth,
  newServer, newServerMode), NewServerAlloc, AppliedOn, AuthSrv, BuildGap, BuiltRestart, CrashInterim, the Inv* files,
  KVStoreApi, KVWorkloadRevs, LeaseApi, MemberDirLaws, RaftNodeApi, RestartLeasesOn, ServerOn, StopApi, WalApi,
  rafthttp MemberNet/Net, v3compactor BootCfg, apply Contracts, mvcc InvStore, Spec `EtcdServer__applyAll`, bootstrap,
  bootstrapRestartBranch, lease NewLessor/`lessor__Renew`, zap Defs.

**Groups E listed with no direct use.** restartN, leaseN, putgetN, txnlinfaultsN, the k8s starts (etcd3, compactor,
dist) and cluster3 never name a NewServer form. They reach it only through etcdstart's specs (`newServerMode.spec`,
`specAt`/`specF`/`specRestart`, then `newServer`, `BuildServer`, `StartServer`, `NewMember`, `StartCompactingServer`,
`StartPeriodicServer`). Porting etcdstart's `newServerMode` (one proof file, four spec variants) and its Link entries
covers all of them, as long as etcdstart's own posts keep their shape. etcdstart's `Alloc*.lean` (Alloc, Alloc3,
Alloc3On, AllocN, AllocNOn) use the `NewServerAlloc`/`NewServerAllocOn` vocabulary, not the forms.

### Per form: files naming it in code

| form | defined in | files using it (besides the definer) |
|---|---|---|
| `specGAtA` | Spec NewServer:508 | Proof NewServer (wp_proofGAtA), NewServerOneProof (hF), NewServerOneLinked, Results, dist/NewServerDist, AdequacyMember (`wp_NewServerGAtA`), etcdstart newServerMode, etcdstart Link: **8** |
| `specGAt` | Spec NewServer:407 | Proof NewServer, Results, etcdstart newServerMode, etcdstart Link: **4** |
| `specG` | Spec NewServer:154 | Proof NewServer, Results, auth/startServer, auth3/startMember, etcdstart StartMemberAuth, etcdstart newServerMode, etcdstart Link: **7** |
| `specRAt` | Proof NewServerRAt:367 (defs tier) | NewServerR (wp_proofRAt, wp_proofRG), NewServerOneProof (hR), NewServerOneLinked, Results: **4** |
| `specR` | Spec NewServerR:61 | NewServerRAt (`specR_of_RAt`), NewServerR (wp_proofR), Results, etcdstart newServerMode, etcdstart Link: **5** |
| `specG_dist` | Spec dist/NewServerDist:61 | dist/NewServerDist (proof), dist/server/MainLogger (hypothesis), AdequacyMember (supplies it): **3** |
| `specC` | Spec NewServerCrash:52 | **0** (imported by MemberSlotAlloc and NewServerRAt; no use in code) |
| `specCase` / `NewServer.arm.law` (= `specCase κ ds`) | Spec NewServer:612 / NewServerArm:47 | NewServerArm, NewServerOneProof, NewServerOneLinked, EtcdBootCOff, ClusterStartCC, MemberCrashBoot, SlotRealize, BootOnlyRobust: **8** |
| `NewServer.spec` | Spec NewServer:646 | **0** in the main tree (SpecPlan's own `NewServer.spec` is separate) |
| `specCaseComp` | RestartComp:258 (DRAFT) | RestartComp only (`newServerR_of_specCaseComp`, `sorry`) |

### Per group

| group | files |
|---|---|
| server's own (definers + proofs + Results) | 11 (4 Spec, 7 Proof) |
| dist, first start (`specG_dist`/GAtA) | 3 (NewServerDist, MainLogger, AdequacyMember) |
| dist, crash/robust (`arm.law`, `specCaseComp`) | 6 (EtcdBootCOff, ClusterStartCC, MemberCrashBoot, SlotRealize, RestartComp, BootOnlyRobust) |
| auth | 2 (auth/startServer, auth3/startMember) |
| etcdstart | 3 Lean (StartMemberAuth, newServerMode, Link) + the Link list |
| restartN / leaseN / putgetN / txnlinfaultsN / k8s / cluster3 | 0 direct (through etcdstart) |
| etcdstart's Alloc* | 0 (NewServerAlloc vocabulary) |
| other | 1 (SpecPlan, separate tree, already a single `NewServer.spec`) |

## Checklist

Tier and reach: A / C / TLR (spec = the Spec cone of a TopLevelRobustness; proof = its Proof cone).

### Server's own

- [ ] `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`: **defines** specG, specGAt, specGAtA, specCase,
  spec. Tier spec. Reached by A, C, TLR spec and TLR proof (vocabulary for every server spec).
- [ ] `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerR.lean`: **defines** specR. Tier spec. Reached by A, C, TLR spec and TLR proof.
- [ ] `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerCrash.lean`: **defines** specC (no code user). Tier spec.
  Reached by A, C and TLR proof (imported by MemberSlotAlloc and NewServerRAt).
- [ ] `Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`: **core proof** wp_proofGAtA (:3070,
  plus `_keeps` :214); **derives** wp_proofGAt from GAtA (:3242) and wp_proofG from GAt (:3426). Tier proof. Reached by A, C and TLR proof.
- [ ] `Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerRAt.lean`: **defines** specRAt (:367); **derives**
  `specR_of_RAt` (:489). Tier defs. Reached by A, C and TLR proof.
- [ ] `Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerR.lean`: **core proof** wp_proofRAt (:3169), wp_proofRG
  (:136); wp_proofR (:3316) by `specR_of_RAt`. Tier linking. Reached by A, C and TLR proof.
- [ ] `Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerArm.lean`: **defines** `NewServer.arm.law κ ds :=
  specCase κ ds` (:47), `dsProved` (:33), `arm_law_gen_stopped` (:59). Tier defs. Reached by A and C, not TLR.
- [ ] `Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerOneProof.lean`: **derives** specCase: wp_proof_fresh (hF :
  specGAtA, :299), wp_proof_stopped (hR : specRAt, :126), wp_proof_gated (arm.law, :210), `NewServer.wp_proof` (:381,
  all κ ds). Tier proof. Reached by none of A, C or TLR.
- [ ] `Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerOneLinked.lean`: **Link**: wp_NewServerOne (=
  `NewServer.wp_proof wp_NewServerGAtA wp_NewServerRAt κ ds hU`), wp_NewServerSoloFresh, wp_NewServerSoloStopped.
  Tier linking. Reached by none of A, C or TLR (no top-level result uses the one triple yet).
- [ ] `Proof/go_etcd_io/etcd/server/v3/etcdserver/Results.lean`: **Results**: wp_NewServerG/GAt/GAtA/R/RAt. Tier linking. Reached by A, C and TLR proof.

### dist, first start

- [ ] `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewServerDist.lean`: **defines** specG_dist (`[π :
  NetProtoGS] (on : Bool)`). Tier spec. Reached by A, C and TLR proof.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewServerDist.lean`: **derives** specG_dist from
  specGAtA (`NewServer_dist.wp_proof`). Tier proof. Reached by A, C and TLR proof.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/MainLogger.lean`: **caller proof applies**
  specG_dist (hypothesis `wp_NewServer_dist`). Tier proof. Reached by A, C and TLR proof.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/AdequacyMember.lean`: **Link**: `(fun on =>
  NewServer_dist.wp_proof wp_NewServerGAtA on)` (:144). Tier linking. Reached by A, C and TLR proof.

### dist, crash/robust (the case form)

- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/EtcdBootCOff.lean`: **statement names**
  arm.law: theorem A's premises at `(.gen …, .fresh ctxs)` and `(.gen …, .crashed w)` (:91, :98). Tier linking. It is theorem A.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/ClusterStartCC.lean`: **statement names**
  arm.law: `clusterStartDCC`'s hNSF/hNSC (:134, :139), the same two cases. Tier linking. Reached by A; it is C.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/MemberCrashBoot.lean`: **caller proof applies**
  arm.law (:194, :199, :523, :925). Tier linking. Reached by A and C.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/robust/SlotRealize.lean`: **statement names /
  applies** arm.law (:694, :699, :725, :730, :782, :789). Tier linking. Not reached by A, C or TLR (robust scaffold).
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/robust/RestartComp.lean`: **defines**
  `CompCustody`, specCaseComp (DRAFT); `newServerR_of_specCaseComp` (`sorry`) takes it as hSC. Tier defs. Not reached by A, C or TLR.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/bootonly/BootOnlyRobust.lean`: **statement names**
  arm.law (:558, :565). Tier linking. Not reached by A, C or TLR's imports.
  (Note: bootonly has a Spec `TopLevelRobustness`, but its cone does not contain this module.)

### auth

- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/auth/startServer.lean`: **caller proof applies** specG
  (hypothesis `wp_NewServer`). Tier proof. Not reached by A, C or TLR.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/auth3/startMember.lean`: **caller proof applies** specG
  (hypothesis `wp_NewServer`). Tier proof. Not reached by A, C or TLR.

### etcdstart (and through it restartN, leaseN, putgetN, txnlinfaultsN, k8s, cluster3, restart, lease*, watch, …)

- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/newServerMode.lean`: **caller proof applies** specG
  (`newServerMode.spec`), specGAt (`specAt`), specGAtA (`specF`), specR (`specRestart`). Tier proof. Reached by A, C and TLR proof.
  The one port that moves every indirect caller.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/StartMemberAuth.lean`: **caller proof applies**
  specG. Tier proof. Not reached by A, C or TLR.
- [ ] `Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/Link.lean`: **Link**: wp_NewServerG/GAt/GAtA/R.
  Tier linking. Reached by A, C and TLR proof.
- [ ] `etc/link-lean-first-common.txt` (not Lean; the generator's list for etcdstart's Link): lines 10, 29, 38, 45
  (`etcdserver_NewServer+G/+GAt/+GAtA/+R: @`) and 24, 30, 39, 46 (`etcdstart_newServerMode*` over them).

### other

- [ ] `SpecPlan/Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`: the spec plan's own `NewServer.spec`, in a
  separate tree with no proofs (tier: base, per tier-check). Already one spec; only check it agrees with the canonical one (convergence rule).

## Can each older form become a corollary of `NewServer.spec` / `specCaseComp`?

The bundles' intro laws exist (`MemberDirLaws`: `envOk_intro`, `cfgOk_intro`, `kvMember_intro`; `srvReqIds_intro`,
`lease.lessorFresh_intro`, `auth.namesFresh_on_iff`/`namesFresh_true_iff_srv`, `rafthttp.memberNet_intro`,
`snap.dirFresh_intro`, `raft.nodeStartAt_boot_iff`). So the **preconditions** of the old forms can be packed into
specCase's bundles, provided the caller supplies `cfgOk`'s extra ties (`ForceNewCluster' = false`,
`DedicatedWALDir' = srvWalDirOf DataDir'`), which `cfgOk_intro` takes as hypotheses. The **posts** are where the
forms differ.

- **specGAtA: no, not as stated.** Its post is the first-start form `srvBuiltG … (W64 0) (W64 0) bootKVOn ∗
  srvBuildGap … (W64 0) (W64 0)`, with `at₀ = 0`, and `lease.srvInv srv E m`. specCase's post has
  `MemberDir.srvBuiltS` (= `srvBuiltRC`, the restart form) with `at₀` existential, and `srvLeaseRun` (`srvInvAt`). The
  conversion goes one way only: `srvBuiltG_S` uses `isServerBuilt_of_gapM` and `isServerBuiltM_RC`, and AuthCompRows'
  docstring says "one way … until then `⊣⊢`". `lease.srvInv_srvInvAt` also goes one way. specCase (solo, fresh) is
  proved *from* GAtA (`wp_proof_fresh`), so GAtA stays the core lemma that the proof uses. It stops being a published
  form once nothing outside the server takes it.
- **specGAt, specG: no**, for the same post reason (both are corollaries of GAtA today). Their callers (auth,
  auth3, StartMemberAuth, etcdstart newServerMode) can **move to specCase (solo, fresh)** if they consume the server
  only through `EtcdServer.Start` (whose pre is `isServerBuiltC` over the restart form) and `leaseTTLRowR`, which
  `srvLeaseRun (.fresh _)` keeps. That holds for etcdstart's posts, which expose `leaseTTLRowR` and not `srvBuiltG`.
  I did not check every downstream consumer of auth/startServer's post.
- **specG_dist: no, as stated.** Its post exposes `srvBuiltG ∗ srvBuildGap` (Spec dist/NewServerDist:285, :289) and
  `lease.srvInv`. MainLogger can move to specCase (solo, fresh) by the same argument: it feeds Start. specG_dist
  also adds `[π : NetProtoGS]` and `on : Bool`. `on` is vestigial since no-mode N3 m5a (every server is auth on),
  and the net side is `memberNet`'s instance.
- **specR: yes.** Its pre is specCase (solo, stopped): `srvMemberDir .solo (.stopped w)` is `srvDiskImageAt` with
  `restartNames`/`¬clusterNoSnap`, and `bootContract _ (.stopped _)` is `bootstrapRestartContract ∗ retention = 0`.
  Its post has the same `(A',D')` disjunction (= `dsStart (.stopped w)`), `srvBuiltR` = `srvBuiltS` (`srvBuiltR_S`
  is `.rfl` after `startKV_restart`), and the lease existential is `srvLeaseRun (.stopped _)` without its `True`.
  srvModeOk (stopped) is its `au = false ∧ lm ≠ revocable`. So specR can be a corollary of specCase (solo, stopped)
  through the intro and elim laws.
- **specRAt: no.** Its pre takes only `bootstrapAtR cfg U γ id N dir σ i A D M`, the contract's instance at the
  image's witnesses. specCase's `bootContract (.stopped _)` is the whole `bootstrapRestartContract`, which implies
  `bootstrapAtR` but not the reverse. So specRAt is strictly stronger and can't be derived. Like GAtA it is the core
  lemma (`wp_proof_stopped`'s hR). It can become internal: unexported, a callee only of `NewServer.wp_proof`.
- **specC: delete.** It has no code user and no proof. Its content is specCase (solo, crashed): MemberDir's
  docstring says `srvMemberDir .solo (.crashed w)` is "`specC`'s image" with specC's premises. That case is a gated
  arm (`arm.law`, not proved).
- **specCase / arm.law: stays.** It is the case form. `arm.law` is the gated open law for the unproved cases:
  (gen, fresh), (gen, crashed), (solo, crashed). **Theorem A's and clusterStartDCC's statements name it** at
  (gen, fresh) and (gen, crashed). Removing it, or changing those premises, is a theorem-A statement change and needs
  a ruling first.
- **specCaseComp: not a corollary of `NewServer.spec` as it stands.** It is specCase over a `CompCustody K` (four
  rows: dir, boot, run, err) with keep mode fixed `true`. specCase over `SrvCustody`'s `.gen` would need `K.dir ⊢
  srvMemberDir (.gen …) ds` and `srvDirRun (.gen …) ⊢ K.run`. compK's crashed dir is the stores' client sides (the WAL
  store's half, the data store at `run false`), not `srvCrashImageRest ∗ srvKeepInv` at a slot key. compK's boot at
  `.crashed` is the restart branch over M4-A's `bootstrapWALFromSnapshot` and M4-B's open, not
  `bootstrapCrashContract`. The two can't be bridged as stated. The route to one spec: add a custody case
  (`SrvCustody.comp K`, or replace `.gen` by it), so that specCaseComp *is* `specCase (.comp K) ds` and the `.gen`
  rows go once SlotRealize, EtcdBootCOff and ClusterStartCC are off them. That last step again touches theorem A's
  statement.

**Forms that can't move as stated:** specGAtA, specGAt, specG, specG_dist (post: first-start `srvBuiltG ∗
srvBuildGap` with `at₀ = 0`; the conversion to srvBuiltS is one way), and specRAt (pre: only `bootstrapAtR`, weaker
than specCase's `bootstrapRestartContract`). GAtA and RAt stay as the core lemmas behind `NewServer.wp_proof`. G, GAt
and G_dist go once their callers are ported to specCase (solo, fresh). specR becomes a corollary; specC is deleted;
specCaseComp joins specCase as a custody case.
